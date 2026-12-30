module

public import InvariantTensorRank.Point
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Tensor

variable {K E ι : Type*} [Field K] [Field E] [Fintype ι] [DecidableEq ι]
variable {I : ι → Type*} [∀ i, Fintype (I i)] {m n : ℕ}

theorem le_of_all_powers {x y C : ℝ} (hy : 0 ≤ y)
    (h : ∀ n : ℕ, 0 < n → x ^ n ≤ C * y ^ n) : x ≤ y := by
  by_contra! hn
  rcases hy.eq_or_lt with h0|hp
  · subst y
    simpa using (h 1 (by decide)).trans_lt (by simpa using hn : C * (0 : ℝ)^1 < x)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (max C 1) ((one_lt_div hp).mpr hn)
  have hpos : 0 < k := Nat.pos_of_ne_zero fun he => by
    rw [he,pow_zero] at hk
    exact (not_lt_of_ge (le_max_right C 1)) hk
  rw [div_pow] at hk
  exact (not_lt_of_ge (h k hpos)) ((lt_div_iff₀ (by positivity)).mp
    ((le_max_left C 1).trans_lt hk))

theorem asymptotic_pow (X : (∀ i, I i) → K) (hn : 0 < n) :
    asymptoticRank X ^ n ≤ rank (power X n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hh := pow_le_pow_left₀ (asymptotic_nonneg X) (ciInf_le (root_bdd X) m) (m+1)
  rw [rootRank, Real.rpow_inv_natCast_pow (by positivity) hn.ne'] at hh
  exact hh

theorem rank_extend (φ : K →+* E) (X : (∀ i, I i) → K) : rank (φ ∘ X) ≤ rank X := by
  obtain ⟨a,u,hu⟩ := rank_spec X
  exact rank_le ⟨fun j => φ (a j), fun j i x => φ (u j i x), fun x => by
    simp only [Function.comp_apply, hu, map_sum, map_mul, map_prod]⟩

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)] in
theorem power_extend (φ : K →+* E) (X : (∀ i, I i) → K) (n : ℕ) :
    power (φ ∘ X) n = φ ∘ power X n := by ext x; simp [power]

theorem asymptotic_extend (φ : K →+* E) (X : (∀ i, I i) → K) :
    asymptoticRank (φ ∘ X) ≤ asymptoticRank X := by
  refine ciInf_mono (root_bdd _) fun n => Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  rw [power_extend]
  exact Nat.cast_le.mpr (rank_extend _ _)

theorem rank_reindex_power (X : (∀ i, I i) → K) (m n : ℕ) :
    rank (power X (n*m)) ≤ rank (power (power X m) n) := by
  have h : pull (power (power X m) n) (J := fun i => Fin (n*m) → I i)
      (fun _ x j k => x (finProdFinEquiv (j,k))) = power X (n*m) := by
    funext x
    unfold pull power
    rw [← Equiv.prod_comp finProdFinEquiv (fun j => X fun i => x i j), Fintype.prod_prod_type]
  simpa only [h] using rank_pull (power (power X m) n) (J := fun i => Fin (n*m) → I i)
    (fun _ x j k => x (finProdFinEquiv (j,k)))

variable [Algebra K E]

theorem rank_finite_extension [FiniteDimensional K E] (X : (∀ i, I i) → K) :
    rank X ≤ rank (algebraMap K E ∘ X) * Module.finrank K E ^ Fintype.card ι := by
  let Y := algebraMap K E ∘ X
  obtain ⟨a,u,hu⟩ := rank_spec Y
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := E))
  let b := Module.finBasis K E
  let J := Fin (Module.finrank K E)
  let c : Fin (rank Y) × (ι → J) → K := fun t => φ (a t.1 * ∏ i, b (t.2 i))
  let v : Fin (rank Y) × (ι → J) → ∀ i, I i → K :=
    fun t i x => b.repr (u t.1 i x) (t.2 i)
  have H : Decomposes X (Fintype.card (Fin (rank Y) × (ι → J))) := by
    refine of_family X c v fun x => ?_
    have he : X x = φ (Y x) := by
      change X x = φ (algebraMap K E (X x))
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hφ, smul_eq_mul, mul_one]
    rw [he, hu, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hloc (i : ι) : u j i (x i) = ∑ r : J, b.repr (u j i (x i)) r • b r :=
      (b.sum_repr _).symm
    rw [Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => hloc i)]
    rw [Fintype.prod_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [c, v, Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod]
    rw [mul_left_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  simpa only [Fintype.card_prod, Fintype.card_fun, J, Fintype.card_fin, Y] using rank_le H

theorem descend_power [FiniteDimensional K E] (X : (∀ i, I i) → K)
    (hm : 0 < m) :
    asymptoticRank X ^ m ≤ rank (algebraMap K E ∘ power X m) := by
  let C := Module.finrank K E ^ Fintype.card ι
  refine le_of_all_powers (C := (C : ℝ)) (by positivity) fun n hn => ?_
  rw [← pow_mul, Nat.mul_comm m]
  refine (asymptotic_pow X (Nat.mul_pos hn hm)).trans ?_
  have h := (rank_reindex_power X m n).trans
    (rank_finite_extension (E := E) (power (power X m) n))
  rw [← power_extend] at h
  have h' := h.trans (Nat.mul_le_mul_right _ (rank_power _ n))
  rw [mul_comm (_ ^ n) (_ ^ Fintype.card ι)] at h'
  exact_mod_cast h'

theorem finite_witness [Algebra.IsAlgebraic K E] (X : (∀ i, I i) → K) :
    ∃ F : IntermediateField K E, FiniteDimensional K F ∧
      rank (algebraMap K F ∘ X) ≤ rank (algebraMap K E ∘ X) := by
  classical
  let Y := algebraMap K E ∘ X
  obtain ⟨a,u,hu⟩ := rank_spec Y
  let v : Fin (rank Y) × (Σ i, I i) → E := fun t => u t.1 t.2.1 t.2.2
  let S := Set.range a ∪ Set.range v
  have : Finite S := ((Set.finite_range a).union (Set.finite_range v)).to_subtype
  let F := IntermediateField.adjoin K S
  have hF : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isIntegral (K := K)).1 x)
  let b : Fin (rank Y) → F := fun j =>
    ⟨a j,IntermediateField.subset_adjoin K S (Or.inl ⟨j,rfl⟩)⟩
  let w : Fin (rank Y) → ∀ i, I i → F := fun j i t =>
    ⟨u j i t,IntermediateField.subset_adjoin K S (Or.inr ⟨(j,⟨i,t⟩),rfl⟩)⟩
  refine ⟨F,hF,rank_le ⟨b,w,fun x => ?_⟩⟩
  apply F.val.injective
  rw [Function.comp_apply, map_sum]
  simp only [map_mul, map_prod]
  exact hu x

theorem asymptotic_algebraic [Algebra.IsAlgebraic K E] (X : (∀ i, I i) → K) :
    asymptoticRank (algebraMap K E ∘ X) = asymptoticRank X := by
  refine le_antisymm (asymptotic_extend _ _) (le_ciInf fun n => ?_)
  obtain ⟨F,hF,h⟩ := finite_witness (E := E) (power X (n+1))
  have hle := (descend_power (E := F) X (m := n+1) (by omega)).trans (Nat.cast_le.mpr h)
  rw [← power_extend] at hle
  by_contra! h'
  have hh := pow_lt_pow_left₀ h' (root_nonneg _ _) (show n+1 ≠ 0 by omega)
  rw [rootRank, Real.rpow_inv_natCast_pow (by positivity) (by omega)] at hh
  exact (not_lt_of_ge hle) hh

end Tensor
end InvariantTensorRank
