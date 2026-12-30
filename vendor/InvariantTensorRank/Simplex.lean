module

public import InvariantTensorRank.Top
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section
noncomputable section
namespace InvariantTensorRank
open Module MvPolynomial
open scoped Classical

variable {K σ : Type*} [Field K] [Fintype σ]

/-- With a distinguished coordinate, impose equality in the degree constraint. -/
def simplex (o : Option σ) (D : ℕ) : Set (σ →₀ ℕ) :=
  {a | a.degree ≤ D ∧ ∀ i, o = some i → a.degree = D}

instance simplexFinite (o : Option σ) (D : ℕ) : Fintype (simplex o D) := by
  let f : simplex o D → (σ → Fin (D+1)) := fun a i =>
    ⟨a.val i, Nat.lt_succ_of_le ((Finset.single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans ((Finsupp.degree_eq_sum a.val) ▸ a.property.1))⟩
  exact Fintype.ofInjective f (by
    intro a b eq
    ext i
    exact congrArg Fin.val (congrFun eq i))

theorem simplex_pos (o : Option σ) (D : ℕ) : 0 < Fintype.card (simplex o D) := by
  apply Fintype.card_pos_iff.mpr
  cases o with
  | none => exact ⟨⟨0, by simp [simplex]⟩⟩
  | some i => exact ⟨⟨Finsupp.single i D, by simp [simplex]⟩⟩

/-- Divide all exponents by the dilation factor. Record residues except at a
distinguished coordinate, where the original exponent is forced by the sum. -/
theorem simplex_bound (o : Option σ) (D q : ℕ) :
    Fintype.card (simplex o ((q+1)*D)) ≤
      (q+1)^Fintype.card {i // o ≠ some i} * Fintype.card (simplex o D) := by
  let div (a : σ →₀ ℕ) := Finsupp.equivFunOnFinite.symm fun i => a i / (q+1)
  have hdiv (a : simplex o ((q+1)*D)) : (div a).degree ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos q)
    refine le_trans ?_ a.property.1
    rw [Finsupp.degree_eq_sum,Finsupp.degree_eq_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Nat.mul_div_le (a.val i) (q+1)
  let fill (a : simplex o ((q+1)*D)) : simplex o D := by
    cases o with
    | none => exact ⟨div a, hdiv a, fun i h => by cases h⟩
    | some i =>
      refine ⟨div a + Finsupp.single i (D - (div a).degree), ?_⟩
      have := hdiv a
      have eq : (div a + Finsupp.single i (D - (div a).degree)).degree = D := by
        rw [map_add,Finsupp.degree_single,Nat.add_sub_of_le this]
      exact ⟨eq.le,fun _ _ => eq⟩
  have hfill (a : simplex o ((q+1)*D)) (i : σ) (hi : o ≠ some i) :
      (fill a).val i = a.val i / (q+1) := by
    cases o with
    | none => rfl
    | some j =>
      have hji : j ≠ i := fun eq => hi (congrArg some eq)
      change (div a + Finsupp.single j (D - (div a).degree)) i = div a i
      rw [Finsupp.add_apply,Finsupp.single_eq_of_ne hji.symm,add_zero]
  let f : simplex o ((q+1)*D) → ({i // o ≠ some i} → Fin (q+1)) × simplex o D :=
    fun a => (fun i => ⟨a.val i.val % (q+1), Nat.mod_lt _ (Nat.succ_pos q)⟩, fill a)
  suffices Function.Injective f by
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective f this
  intro a b eq
  have he (i : σ) (hi : o ≠ some i) : a.val i = b.val i := by
    have hmod := congrArg Fin.val (congrFun (congrArg Prod.fst eq) ⟨i,hi⟩)
    have hq := (hfill a i hi).symm.trans
      ((congrArg (fun c : simplex o D => c.val i) (congrArg Prod.snd eq)).trans (hfill b i hi))
    exact (Nat.mod_add_div (a.val i) (q+1)).symm.trans
      ((congrArg₂ (· + ·) hmod (congrArg ((q+1) * ·) hq)).trans (Nat.mod_add_div _ _))
  ext i
  by_cases hi : o = some i
  · have hd := (a.property.2 i hi).trans (b.property.2 i hi).symm
    rw [Finsupp.degree_eq_sum,Finsupp.degree_eq_sum,← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ (b.val : σ → ℕ) (Finset.mem_univ i)] at hd
    have hs := Finset.sum_congr (s₁ := Finset.univ.erase i) rfl
      (fun j hj => he j (by rw [hi]; exact fun eq => (Finset.mem_erase.mp hj).1 (Option.some.inj eq).symm))
    rw [hs] at hd
    exact Nat.add_left_cancel hd
  · exact he i hi

end InvariantTensorRank
