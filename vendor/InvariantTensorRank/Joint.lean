module

public import InvariantTensorRank.Taylor

@[expose] public section

/-! Extract the homogeneous component of an ideal-power expression. -/

noncomputable section
namespace InvariantTensorRank

open MvPolynomial


variable {σ K ι : Type*} [Field K]

/-- The two parts of every monomial in the Taylor expansion have a fixed
combined degree. -/
def jointDegree (p : MvPolynomial σ K) (n : ℕ) : Prop :=
  ∀ a b : σ →₀ ℕ, ((taylor p).coeff a).coeff b ≠ 0 → a.degree + b.degree = n

theorem joint_mul_X {p : MvPolynomial σ K} {n : ℕ} (h : jointDegree p n) (i : σ) :
    jointDegree (p * X i) (n + 1) := by
  classical
  intro a b hab
  have ht : taylor (X i : MvPolynomial σ K) = C (X i) + X i := by simp [taylor]
  rw [map_mul, ht, mul_add, mul_comm _ (C (X i)), AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_mul', coeff_mul_X'] at hab
  have dec (d : σ →₀ ℕ) (hd : i ∈ d.support) :
      (d - Finsupp.single i 1).degree + 1 = d.degree := by
    have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hd))
    simpa using congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
  by_cases hb : (if i ∈ b.support then ((taylor p).coeff a).coeff
      (b - Finsupp.single i 1) else 0) = 0
  · rw [hb, zero_add] at hab
    split_ifs at hab with ha
    · have := h _ _ hab
      have := dec a ha
      omega
    · simp at hab
  · split_ifs at hb with hb'
    · have := h _ _ hb
      have := dec b hb'
      omega
    · simp at hb

theorem joint_monomial (d : σ →₀ ℕ) (r : K) : jointDegree (monomial d r) d.degree := by
  classical
  induction d using Finsupp.induction₂ with
  | zero =>
    intro a b hab
    change ((taylor (C r)).coeff a).coeff b ≠ 0 at hab
    simp only [taylor, eval₂Hom_C, RingHom.comp_apply, coeff_C] at hab
    split_ifs at hab with ha
    · rw [coeff_C] at hab
      split_ifs at hab with hb
      · subst a; subst b; simp
      · contradiction
    · simp at hab
  | add_single i k d _ _ ih =>
    rw [monomial_add_single, map_add, Finsupp.degree_single]
    clear * - ih
    induction k with
    | zero => simpa using ih
    | succ k h =>
      rw [pow_succ, ← mul_assoc, ← Nat.add_assoc]
      exact joint_mul_X h i

theorem joint_of_homogeneous {p : MvPolynomial σ K} {n : ℕ} (h : p.IsHomogeneous n) :
    jointDegree p n := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => intro a b hab; simp at hab
  | add p q _ _ hp hq =>
    intro a b hab
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hab
    by_cases hx : ((taylor p).coeff a).coeff b = 0
    · rw [hx, zero_add] at hab
      exact hq a b hab
    exact hp a b hx
  | monomial d r hd =>
    have he : d.degree = n := by rw [Finsupp.degree_eq_weight_one]; exact hd
    rw [← he]
    exact joint_monomial _ _

theorem homogeneous_taylor {p : MvPolynomial σ K} {n : ℕ} (h : p.IsHomogeneous n)
    (a : σ →₀ ℕ) : ((taylor p).coeff a).IsHomogeneous (n - a.degree) := by
  intro b hb
  have hd := joint_of_homogeneous h a b hb
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
  omega

end InvariantTensorRank
