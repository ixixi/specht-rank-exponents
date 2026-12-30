module

public import InvariantTensorRank.Approximation
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.ReesAlgebra

@[expose] public section

/-! The valuative criterion and uniform loss for integral elements over a Rees ring. -/

noncomputable section
namespace InvariantTensorRank

universe u
variable {R : Type u} [CommRing R]

/-- Test membership in the integral closure using all valuation rings of a field. -/
theorem integral_of_bounded {L : Type*} [Field L] [Algebra R L] (x : L)
    (h : ∀ W : ValuationSubring L,
      (∀ a : R, W.valuation (algebraMap R L a) ≤ 1) → W.valuation x ≤ 1) :
    IsIntegral R x := by
  let S := (integralClosure R L).toSubring
  have : IsIntegrallyClosedIn S L := by
    exact (show IsIntegrallyClosedIn ↥(integralClosure R L) L from IsIntegrallyClosedIn.of_isIntegralClosure
      (A := ↥(integralClosure R L)) R)
  change x ∈ S
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := S), Subring.mem_iInf]
  intro V
  exact (V.val.valuation_le_one_iff x).mp <| h V.val fun a =>
    (V.val.valuation_le_one_iff _).mpr (V.property (show algebraMap R L a ∈ S from
      isIntegral_algebraMap))

/-- Valuative test for a coefficient in Rees degree `n`. -/
theorem rees_integral [IsDomain R] (I : Ideal R) (x : R) (n : ℕ)
    (h : ∀ (Γ : Type u) [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ),
      (∀ y, v y ≤ 1) → ∀ r : Γ, 0 < r → r ≤ 1 →
      (∀ y ∈ I, v y ≤ r) → v x ≤ r ^ n) :
    IsIntegral (reesAlgebra I) (Polynomial.monomial n x) := by
  let L := FractionRing (Polynomial R)
  let φ := algebraMap (Polynomial R) L
  apply (isIntegral_algebraMap_iff (B := L)).mp
  apply integral_of_bounded
  intro W hW
  let v := W.valuation.comap (φ.comp Polynomial.C)
  have hbase (p : Polynomial R) (hp : p ∈ reesAlgebra I) :
      W.valuation (φ p) ≤ 1 := hW ⟨p, hp⟩
  have hv (y : R) : v y ≤ 1 := hbase _ ((reesAlgebra I).algebraMap_mem y)
  let z := W.valuation (φ Polynomial.X)
  have hmul (y : R) (hy : y ∈ I) : v y * z ≤ 1 := by
    have hy' : Polynomial.monomial 1 y ∈ reesAlgebra I :=
      reesAlgebra.monomial_mem.mpr (by simpa using hy)
    have hy1 := hbase _ hy'
    rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one, map_mul, map_mul] at hy1
    exact hy1
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
  change v x * z ^ n ≤ 1
  by_cases hz : z ≤ 1
  · exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hz)).trans (hv _)
  have hz' : 0 < z := zero_lt_one.trans (lt_of_not_ge hz)
  have hi : z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_not_ge hz)
  have hn : v x ≤ (z⁻¹) ^ n := by
    apply h _ v hv _ (inv_pos.mpr hz') hi
    intro y hy
    apply le_of_mul_le_mul_right _ hz'
    rw [inv_mul_cancel₀ hz'.ne']
    exact hmul y hy
  exact (mul_le_mul_of_nonneg_right hn zero_le).trans
    (by rw [← mul_pow, inv_mul_cancel₀ hz'.ne', one_pow])

/-- A finite module of integral elements gives a single loss valid in all
degrees. Its module generators need not be homogeneous. -/
theorem uniform_loss (I : Ideal R)
    (h : Module.Finite (reesAlgebra I) (integralClosure (reesAlgebra I) (Polynomial R))) :
    ∃ c : ℕ, ∀ n : ℕ, ∀ x : R, IsIntegral (reesAlgebra I) (Polynomial.monomial n x) →
      x ∈ I ^ (n - c) := by
  classical
  obtain ⟨F, hF⟩ := Module.Finite.iff_fg.mp
    (show Module.Finite (reesAlgebra I)
      (integralClosure (reesAlgebra I) (Polynomial R)).toSubmodule from h)
  let c := F.sup Polynomial.natDegree
  refine ⟨c, ?_⟩
  have coeff (p : Polynomial R) (hp : p ∈ Submodule.span (reesAlgebra I) (F : Set (Polynomial R))) :
      ∀ n, p.coeff n ∈ I ^ (n - c) := by
    induction hp using Submodule.span_induction with
    | mem p hp =>
      intro n
      by_cases hn : n ≤ c
      · simp [Nat.sub_eq_zero_of_le hn]
      have hd : p.natDegree ≤ c := Finset.le_sup (f := Polynomial.natDegree) hp
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge hn))]
      exact Ideal.zero_mem _
    | zero => simp
    | add x y _ _ hx hy =>
      intro n
      rw [Polynomial.coeff_add]
      exact add_mem (hx n) (hy n)
    | smul a p _ hp =>
      intro n
      change (a.val * p).coeff n ∈ _
      rw [Polynomial.coeff_mul]
      apply Ideal.sum_mem
      rintro ⟨i,j⟩ hij
      have heq : i + j = n := Finset.mem_antidiagonal.mp hij
      apply Ideal.pow_le_pow_right (show n - c ≤ i + (j - c) by omega)
      rw [pow_add]
      exact Ideal.mul_mem_mul ((mem_reesAlgebra_iff I _).mp a.property i) (hp j)
  intro n x hx
  have hm : Polynomial.monomial n x ∈ Submodule.span (reesAlgebra I) (F : Set (Polynomial R)) :=
    hF.symm ▸ (show Polynomial.monomial n x ∈
      (integralClosure (reesAlgebra I) (Polynomial R)).toSubmodule from hx)
  simpa using coeff _ hm n

end InvariantTensorRank
