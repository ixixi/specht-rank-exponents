module

public import SpechtRankExponents.Rising
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Two choices of the parameters give reciprocal integers and Catalan numbers. -/
@[expose] public section
noncomputable section
open Polynomial

namespace SpechtRankExponents

private theorem rising_re_pos {a : ℂ} (ha : 0 < a.re) (J : ℕ) : rising a J ≠ 0 := by
  induction J with
  | zero => simp
  | succ j ih =>
    rw [rising_succ]
    refine mul_ne_zero ih ?_
    intro h
    have h' := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at h'
    exact (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg j)).ne' h'

theorem rising_harmonic_admissible (J : ℕ) :
    1 * rising 1 (J+1) * rising 2 J * rising (2-1) J ≠ 0 :=
  mul_ne_zero
    (mul_ne_zero (mul_ne_zero one_ne_zero (rising_re_pos (by simp) _))
      (rising_re_pos (by norm_num) _))
    (rising_re_pos (by norm_num) _)

theorem rising_catalan_admissible (J : ℕ) :
    4 * rising (1/2) (J+1) * rising 2 J * rising (2-1/2) J ≠ 0 :=
  mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (rising_re_pos (by norm_num) _))
      (rising_re_pos (by norm_num) _))
    (rising_re_pos (by norm_num) _)

private theorem risingSeq_two_step (L a : ℂ) {j J : ℕ} (hj : j < J) :
    (2+j) * risingSeq L a 2 J (j+1) = L * (a+j) * risingSeq L a 2 J j := by
  have hs := risingSeq_step L a (rising_re_pos (a := 2) (by norm_num) J) j
  simp [coeff_X_pow,hj.ne'] at hs
  exact sub_eq_zero.mp hs

theorem risingSeq_harmonic {j J : ℕ} (hj : j ≤ J) :
    risingSeq 1 1 2 J j = 1 / (j+1 : ℂ) := by
  induction j with
  | zero => simp [risingSeq]
  | succ j ih =>
    have h₂ : (2:ℂ)+j ≠ 0 := by
      rw [add_comm]
      exact_mod_cast (show j+2 ≠ 0 by omega)
    have h₁ : (j:ℂ)+1 ≠ 0 := by exact_mod_cast (show j+1 ≠ 0 by omega)
    apply mul_left_cancel₀ h₂
    rw [risingSeq_two_step 1 1 hj, ih (by omega), Nat.cast_succ,
      show (j:ℂ)+1+1=2+j by ring]
    field_simp
    ring

theorem risingSeq_catalan {j J : ℕ} (hj : j ≤ J) :
    risingSeq 4 (1/2) 2 J j = ((2*j).choose j : ℂ) / (j+1 : ℂ) := by
  change _ = (j.centralBinom : ℂ) / (j+1 : ℂ)
  induction j with
  | zero => simp [risingSeq]
  | succ j ih =>
    have h₂ : (2:ℂ)+j ≠ 0 := by
      rw [add_comm]
      exact_mod_cast (show j+2 ≠ 0 by omega)
    have h₁ : (j:ℂ)+1 ≠ 0 := by exact_mod_cast (show j+1 ≠ 0 by omega)
    have hc : (j+1 : ℂ) * (j+1).centralBinom = 2*(2*(j:ℂ)+1)*j.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ j
    apply mul_left_cancel₀ h₂
    rw [risingSeq_two_step 4 (1/2) hj, ih (by omega), Nat.cast_succ,
      show (j:ℂ)+1+1=2+j by ring]
    field_simp
    rw [mul_assoc 2, hc]
    ring

end SpechtRankExponents
