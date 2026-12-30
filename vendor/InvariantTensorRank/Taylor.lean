module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import InvariantTensorRank.Gauss
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Hasse coefficients and a family of one-variable Gauss tests for them. -/

open MvPolynomial
noncomputable section

namespace InvariantTensorRank

variable {K σ : Type*} [Field K]

/-- Taylor expansion in new variables with the original ring as coefficients. -/
def taylor : MvPolynomial σ K →+* MvPolynomial σ (MvPolynomial σ K) :=
  eval₂Hom (C.comp C) (fun i => C (X i) + X i)

/-- Restrict to the line joining the generic point to `ξ`. -/
def line (ξ : σ → K) : MvPolynomial σ K →+* Polynomial (MvPolynomial σ K) :=
  eval₂Hom (Polynomial.C.comp C) (fun i =>
    Polynomial.C (X i) + Polynomial.C (C (ξ i) - X i) * Polynomial.X)

theorem line_zero (ξ : σ → K) (p : MvPolynomial σ K) :
    (line ξ p).coeff 0 = p := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  have h : (Polynomial.evalRingHom 0).comp (line ξ) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [line, eval₂Hom_X']
  exact DFunLike.congr_fun h p

theorem line_one (ξ : σ → K) (p : MvPolynomial σ K) :
    Polynomial.eval 1 (line ξ p) = C (eval ξ p) := by
  have h : (Polynomial.evalRingHom 1).comp (line ξ) = C.comp (eval ξ) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [line, eval₂Hom_X']
  exact DFunLike.congr_fun h p

theorem line_taylor (ξ : σ → K) (p : MvPolynomial σ K) :
    line ξ p = eval₂Hom Polynomial.C
      (fun i => Polynomial.C (C (ξ i) - X i) * Polynomial.X) (taylor p) := by
  have h : line ξ = (eval₂Hom Polynomial.C
      (fun i => Polynomial.C (C (ξ i) - X i) * Polynomial.X)).comp taylor := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [line, taylor, eval₂Hom_X']
  exact DFunLike.congr_fun h p

variable [Fintype σ]

theorem degree_line (ξ : σ → K) {p : MvPolynomial σ K} {D : ℕ}
    (hp : p ∈ restrictDegree σ K D) :
    (line ξ p).natDegree ≤ Fintype.card σ * D := by
  classical
  rw [as_sum p, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a ha
  rw [line, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [RingHom.comp_apply, Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [← Finset.card_univ, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  refine Polynomial.natDegree_pow_le.trans ?_
  have hb : (Polynomial.C (X i : MvPolynomial σ K) +
      Polynomial.C (C (ξ i) - X i) * Polynomial.X).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  have haD := (mem_restrictDegree _ _ _).mp hp a ha i
  exact (Nat.mul_le_mul_left (a i) hb).trans (by simpa using haD)

/-- A valuation of arbitrary rank bounded on the polynomial ring. -/
structure Test (σ K Γ : Type*) [Field K] [LinearOrderedCommGroupWithZero Γ] where
  v : Valuation (MvPolynomial σ K) Γ
  bounded : ∀ p, v p ≤ 1

namespace Test

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (V : Test σ K Γ) (ξ : σ → K)

omit [Fintype σ] in
theorem constant {a : K} (ha : a ≠ 0) : V.v (C a) = 1 := by
  apply le_antisymm (V.bounded _)
  calc
    1 = V.v (C a * C a⁻¹) := by rw [← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
    _ = V.v (C a) * V.v (C a⁻¹) := map_mul _ _ _
    _ ≤ V.v (C a) := mul_le_of_le_one_right zero_le (V.bounded _)

/-- Gauss test at a fixed radius. -/
def weight (c : Γ) (p : MvPolynomial σ K) := gauss V.v c (line ξ p)

omit [Fintype σ] in
theorem weight_le {c : Γ} (hc : 0 < c) (hc1 : c ≤ 1) (p : MvPolynomial σ K) :
    V.weight ξ c p ≤ 1 := by
  obtain ⟨i, hi, _⟩ := gauss_min V.v c (line ξ p)
  unfold weight
  rw [hi]
  exact (mul_le_of_le_one_right zero_le (pow_le_one₀ hc.le hc1)).trans (V.bounded _)

omit [Fintype σ] in
theorem le_weight {c : Γ} (_hc : 0 < c) (p : MvPolynomial σ K) :
    V.v p ≤ V.weight ξ c p := by
  simpa [weight, line_zero] using le_gauss V.v c (line ξ p) 0

omit [Fintype σ] in
theorem weight_mul {c : Γ} (hc : 0 < c) (p q : MvPolynomial σ K) :
    V.weight ξ c (p * q) = V.weight ξ c p * V.weight ξ c q := by
  simp only [weight, map_mul, gauss_mul V.v c hc]

omit [Fintype σ] in
theorem weight_pow {c : Γ} (hc : 0 < c) (p : MvPolynomial σ K) (n : ℕ) :
    V.weight ξ c (p ^ n) = V.weight ξ c p ^ n := by
  exact (gaussValuation V.v c hc |>.comap (line ξ)).map_pow p n

/-- A nonzero evaluation at the far end of the line prevents a loss of more
than the degree in the line parameter. -/
theorem weight_lower {c : Γ} (hc : 0 < c) (hc1 : c ≤ 1)
    {p : MvPolynomial σ K} {D : ℕ} (hp : p ∈ restrictDegree σ K D)
    (he : eval ξ p ≠ 0) : c ^ (Fintype.card σ * D) ≤ V.weight ξ c p := by
  have h : V.v (Polynomial.eval 1 (line ξ p)) = 1 := by
    rw [line_one, V.constant he]
  rw [Polynomial.eval_eq_sum_range] at h
  simp only [one_pow, mul_one] at h
  let F := Finset.range ((line ξ p).natDegree + 1)
  have aux : ∃ i ∈ F, 1 ≤ V.v ((line ξ p).coeff i) := by
    by_contra! hlt
    exact (V.v.map_sum_lt one_ne_zero hlt).ne h
  obtain ⟨i, hi, hi1⟩ := aux
  have hiD := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans (degree_line ξ hp)
  exact (pow_le_pow_of_le_one hc.le hc1 hiD).trans
    ((le_mul_of_one_le_left (pow_nonneg hc.le _) hi1).trans
      (le_gauss V.v c _ i))

theorem term_weight (c : Γ) (a : σ →₀ ℕ) (b : MvPolynomial σ K) :
    gauss V.v c
      (eval₂Hom Polynomial.C (fun i =>
        Polynomial.C (C (ξ i) - X i) * Polynomial.X) (monomial a b)) =
      V.v (b * ∏ i, (C (ξ i) - X i) ^ a i) * c ^ (∑ i, a i) := by
  classical
  rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [mul_pow, ← map_pow]
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, ← mul_assoc,
    ← map_mul, Polynomial.C_mul_X_pow_eq_monomial, gauss_monomial]

/-- Bound on the coefficients of low Taylor orders at one test. -/
def controls (r : Γ) (t A : ℕ) (g : MvPolynomial σ K) (s : ℕ) : Prop :=
  ∀ a : σ →₀ ℕ, A * ∑ i, a i ≤ s →
    V.v ((taylor g).coeff a) ≤ r ^ (t * (s - ∑ i, a i))

/-- Low Taylor orders are controlled by hypothesis. The Gauss weight absorbs
every high order without any hypothesis on the corresponding coefficient. -/
theorem weight_upper {r : Γ} (hr : 0 < r) (hr1 : r ≤ 1)
    {t A s : ℕ} (hA : 0 < A) {g : MvPolynomial σ K} (h : V.controls r t A g s) :
    V.weight ξ (r ^ (t * A)) g ≤ r ^ (t * s) := by
  classical
  unfold weight
  rw [line_taylor, as_sum (taylor g), map_sum]
  apply (gaussValuation V.v (r ^ (t * A)) (pow_pos hr _)).map_sum_le
  intro a _
  change gauss V.v _ _ ≤ _
  rw [term_weight, map_mul, ← pow_mul]
  let k := ∑ i, a i
  have le : k ≤ A * k := Nat.le_mul_of_pos_left _ hA
  refine (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right zero_le (V.bounded _)) (pow_nonneg hr.le _)).trans ?_
  by_cases ha : A * k ≤ s
  · refine (mul_le_mul_of_nonneg_right (h a ha) (pow_nonneg hr.le _)).trans ?_
    rw [← pow_add, mul_assoc t A, ← mul_add]
    apply pow_le_pow_of_le_one hr.le hr1
    exact Nat.mul_le_mul_left t (show s ≤ s - k + A * k by omega)
  · refine (mul_le_of_le_one_left (pow_nonneg hr.le _) (V.bounded _)).trans ?_
    rw [mul_assoc t A]
    exact pow_le_pow_of_le_one hr.le hr1 (Nat.mul_le_mul_left t (le_of_not_ge ha))

omit [Fintype σ] in
/-- The absolute-value ball is a linear subspace over the constant field. -/
def ball (c B : Γ) (hc : 0 < c) (hB : 0 ≤ B) : Submodule K (MvPolynomial σ K) where
  carrier := {p | V.weight ξ c p ≤ B}
  add_mem' := by
    intro p q hp hq
    change V.weight ξ c (p + q) ≤ B
    rw [weight, map_add]
    exact (gauss_add _ _ _ _).trans (max_le hp hq)
  zero_mem' := by
    exact ((gaussValuation V.v c hc).comap (line ξ)).map_zero.trans_le hB
  smul_mem' := by
    intro a p hp
    change V.weight ξ c (a • p) ≤ B
    rw [smul_eq_C_mul, weight_mul _ _ hc]
    have h : V.weight ξ c (C a) ≤ 1 := by
      rw [weight, line, eval₂Hom_C, RingHom.comp_apply, ← Polynomial.monomial_zero_left, gauss_monomial, pow_zero, mul_one]
      exact V.bounded _
    exact (mul_le_of_le_one_left (zero_le.trans (V.le_weight ξ hc _)) h).trans hp

end Test
end InvariantTensorRank
