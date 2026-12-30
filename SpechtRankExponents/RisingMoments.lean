module

public import SpechtRankExponents.Convolution
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.FieldSimp

/-! Truncated ratios of rising factorials. We retain the scale L in the
differential identity, so its two distinguished roots are 0 and L. -/
@[expose] public section
noncomputable section
open Polynomial

namespace SpechtRankExponents

def rising (a : ℂ) (n : ℕ) : ℂ := (ascPochhammer ℂ n).eval a

@[simp] theorem rising_zero (a : ℂ) : rising a 0 = 1 := by simp [rising]

theorem rising_succ (a : ℂ) (n : ℕ) :
    rising a (n+1) = rising a n * (a + n) := ascPochhammer_succ_eval _ _

theorem rising_ne_zero_of_le {a : ℂ} {i J : ℕ} (h : rising a J ≠ 0)
    (hi : i ≤ J) : rising a i ≠ 0 := by
  induction hi with
  | refl => exact h
  | step _ ih =>
    rw [rising_succ] at h
    exact ih (left_ne_zero_of_mul h)

def risingSeq (L a b : ℂ) (J j : ℕ) : ℂ :=
  if j ≤ J then L ^ j * rising a j / rising b j else 0

variable {L a b : ℂ} {J e h : ℕ}

theorem risingSeq_ne_zero (hL : L ≠ 0) (ha : rising a (J+1) ≠ 0)
    (hb : rising b J ≠ 0) (he : e ≤ J) : risingSeq L a b J e ≠ 0 := by
  rw [risingSeq, ite_eq_left he]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hL) (rising_ne_zero_of_le ha (by omega)))
    (rising_ne_zero_of_le hb he)

theorem risingSeq_step (L a : ℂ) (hb : rising b J ≠ 0) (j : ℕ) :
    (b + j) * risingSeq L a b J (j+1) - L * (a+j) * risingSeq L a b J j =
      -L * (a+J) * risingSeq L a b J J * (X ^ j : ℂ[X]).coeff J := by
  rcases lt_trichotomy j J with hj | rfl | hj
  · have hb' := rising_ne_zero_of_le hb (show j+1 ≤ J by omega)
    rw [rising_succ] at hb'
    have h₁ := left_ne_zero_of_mul hb'
    have h₂ := right_ne_zero_of_mul hb'
    rw [risingSeq, ite_eq_left (by omega), risingSeq, ite_eq_left hj.le, rising_succ,
      rising_succ, pow_succ, coeff_X_pow]
    split
    · omega
    field_simp
    ring
  · simp [risingSeq]
  · simp [risingSeq, not_le.mpr hj, show ¬(j+1 ≤ J) by omega, coeff_X_pow, hj.ne]

/-- The Euler derivative acts diagonally on the monomial basis. -/
theorem euler_coeff (f : ℂ[X]) (i : ℕ) :
    (X * derivative f).coeff i = f.coeff i * i := by
  cases i with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

/-- The differential identity holds in every degree for the zero extension. -/
theorem rising_pair_derivative (L a : ℂ) (hb : rising b J ≠ 0) (F : ℂ[X]) :
    pair (risingSeq L a b J)
      (X * (X - C L) * derivative F + (C b * X - C (L*a)) * F) =
      -L * (a+J) * risingSeq L a b J J * F.coeff J := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, mul_add, mul_add, add_add_add_comm, ← pairMap_apply, map_add,
      pairMap_apply, pairMap_apply, hf, hg, coeff_add, mul_add _ (f.coeff J)]
  | monomial j u =>
    have hd : X * derivative (X ^ j : ℂ[X]) = C (j : ℂ) * X ^ j := by
      ext i
      rw [euler_coeff, coeff_C_mul, coeff_X_pow]
      split
      · subst i
        simp
      · simp
    have he : X * (X - C L) * derivative (C u * X ^ j) +
        (C b * X - C (L*a)) * (C u * X ^ j) =
        C u * (C (b+j) * X ^ (j+1) - C (L * (a+j)) * X ^ j) := by
      rw [derivative_C_mul, pow_succ, map_mul, map_add, map_mul, map_add]
      calc
        _ = C u * (X - C L) * (X * derivative (X ^ j)) +
            (C b * X - C L * C a) * (C u * X ^ j) := by ring
        _ = _ := by rw [hd]; ring
    rw [← C_mul_X_pow_eq_monomial, he, pair_C_mul, ← pairMap_apply, map_sub,
      pairMap_apply, pairMap_apply, pair_C_mul, pair_C_mul, pair_X_pow, pair_X_pow,
      risingSeq_step L a hb, coeff_C_mul]
    ring

/-- The two-root moment, including both endpoints of the truncation. -/
theorem rising_pair_two_roots (L a : ℂ) (hb : rising b J ≠ 0) (he : e+h ≤ J) :
    pair (risingSeq L a b J) (X ^ e * (X - C L)^h) =
      L ^ e * (-L) ^ h * rising a e * rising (b-a) h / rising b (e+h) := by
  induction h generalizing e with
  | zero => simp [risingSeq, show e ≤ J by omega]
  | succ h ih =>
    have hb' := rising_ne_zero_of_le hb (show e+h+1 ≤ J by omega)
    rw [rising_succ] at hb'
    have h₁ := left_ne_zero_of_mul hb'
    have h₂ := right_ne_zero_of_mul hb'
    have heq : X ^ e * (X - C L) ^ (h+1) =
        X ^ (e+1) * (X - C L)^h - C L * (X ^ e * (X - C L)^h) := by
      rw [pow_succ, pow_succ]
      ring
    rw [heq, ← pairMap_apply, map_sub, pairMap_apply, pairMap_apply, pair_C_mul,
      ih (show e+1+h ≤ J by omega), ih (show e+h ≤ J by omega),
      show e+1+h = e+h+1 by omega, show e+(h+1) = e+h+1 by omega,
      rising_succ, rising_succ, rising_succ, pow_succ, pow_succ]
    field_simp
    push_cast
    ring

end SpechtRankExponents
