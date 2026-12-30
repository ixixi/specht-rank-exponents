module

public import InvariantTensorRank.Pivots
public import Mathlib.RingTheory.Jacobson.Ring

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Tensor

variable {K E B ι : Type*} [Field K] [CharZero K] [Field E] [CharZero E]
variable [Fintype B] [Fintype ι] [DecidableEq ι] {I : ι → Type*} [∀ i, Fintype (I i)]

theorem specialize (E : Type*) [Field E] [CharZero E] [IsAlgClosed E]
    (R : Type*) [CommRing R] [Algebra ℚ R] [Algebra.FiniteType ℚ R] [Nontrivial R] :
    Nonempty (R →ₐ[ℚ] E) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing ℚ (R ⧸ m)
  have := Algebra.IsAlgebraic.of_finite ℚ (R ⧸ m)
  exact ⟨(IsAlgClosed.lift (M := E)).comp (Ideal.Quotient.mkₐ ℚ m)⟩

/-- A single finite decomposition, with one extra scalar in the subalgebra,
suffices for specialization at a strict threshold. -/
theorem sublevel_subalgebra (β : (∀ i, I i) → B) (x : B → K) {z : ℝ}
    (hx : asymptoticRank (x ∘ β) < z) (c : K) :
    ∃ (R : Subalgebra ℚ K) (y : B → R), Algebra.FiniteType ℚ R ∧ c ∈ R ∧
      (∀ b, (y b).val = x b) ∧
      ∀ φ : R →ₐ[ℚ] E, asymptoticRank ((φ ∘ y) ∘ β) < z := by
  obtain ⟨n,hn⟩ := exists_lt_of_ciInf_lt hx
  let X := power (x ∘ β) (n+1)
  obtain ⟨a,u,hu⟩ := rank_spec X
  let v : Fin (rank X) × (Σ i, Fin (n+1) → I i) → K := fun t => u t.1 t.2.1 t.2.2
  let S := (Set.range x ∪ Set.range a) ∪ (Set.range v ∪ {c})
  have hS : S.Finite := ((Set.finite_range x).union (Set.finite_range a)).union
    ((Set.finite_range v).union (Set.finite_singleton c))
  let R := Algebra.adjoin ℚ S
  let y : B → R := fun b => ⟨x b,Algebra.subset_adjoin (Or.inl (Or.inl ⟨b,rfl⟩))⟩
  let a' : Fin (rank X) → R := fun j => ⟨a j, Algebra.subset_adjoin (Or.inl (Or.inr ⟨j,rfl⟩))⟩
  let u' : Fin (rank X) → ∀ i, (Fin (n+1) → I i) → R :=
    fun j i t => ⟨u j i t,Algebra.subset_adjoin (Or.inr (Or.inl ⟨(j,⟨i,t⟩),rfl⟩))⟩
  refine ⟨R,y,Algebra.FiniteType.adjoin_of_finite hS,Algebra.subset_adjoin (Or.inr (Or.inr rfl)),
    fun _ => rfl,fun φ => ?_⟩
  have hle : rank (power ((φ ∘ y) ∘ β) (n+1)) ≤ rank X := by
    refine rank_le ⟨fun j => φ (a' j), fun j i t => φ (u' j i t), fun w => ?_⟩
    have he : (∏ t, y (β (fun i => w i t))) = ∑ j, a' j * ∏ i, u' j i (w i) := by
      apply (show Function.Injective R.val from Subtype.val_injective)
      simp only [map_prod, map_sum, map_mul]
      exact hu w
    have e := congrArg φ he
    simp only [map_prod, map_sum, map_mul] at e
    exact e
  exact (ciInf_le (root_bdd _) n).trans_lt ((Real.rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr hle) (by positivity)).trans_lt hn)

/-- A rational linear reconstruction identity valid at all points of
a strict sublevel over an algebraic closure works over every field
of characteristic zero. -/
theorem specialize_equation (E : Type*) [Field E] [CharZero E] [IsAlgClosed E]
    (β : (∀ i, I i) → B) {r : ℕ} (p : Fin r → B) (A : Fin r → B → ℚ) {z : ℝ}
    (h : ∀ y : B → E, asymptoticRank (y ∘ β) < z →
      ∀ b, y b = ∑ j, y (p j) * algebraMap ℚ E (A j b))
    (x : B → K) (hx : asymptoticRank (x ∘ β) < z) (b : B) :
    x b = ∑ j, x (p j) * algebraMap ℚ K (A j b) := by
  by_contra hne
  let d := x b - ∑ j, x (p j) * algebraMap ℚ K (A j b)
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨R,y,hR,hc,hy,hφ⟩ := sublevel_subalgebra (E := E) β x hx d⁻¹
  obtain ⟨φ⟩ := specialize E R
  let c : R := ⟨d⁻¹,hc⟩
  have he : (y b - ∑ j, y (p j) * algebraMap ℚ R (A j b)) * c = 1 := by
    apply (show Function.Injective R.val from Subtype.val_injective)
    simp only [map_mul, map_sub, map_sum, map_one]
    change ((y b).val - ∑ j, (y (p j)).val * algebraMap ℚ K (A j b)) * d⁻¹ = 1
    simp only [hy]
    exact mul_inv_cancel₀ hd
  have he' := congrArg φ he
  have hm := h _ (hφ φ) b
  simp only [Function.comp_apply] at hm
  simp only [map_mul, map_sub, map_sum, AlgHom.commutes, map_one, hm, sub_self, zero_mul] at he'
  exact zero_ne_one he'

end Tensor
end InvariantTensorRank
