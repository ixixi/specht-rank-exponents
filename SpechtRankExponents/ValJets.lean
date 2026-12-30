module

public import SpechtRankExponents.JetKernel
public import SpechtRankExponents.Window
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.Linarith

/-! Valued coefficients in both projective charts, and passage from
bounds on the power to bounds on the initial coefficients. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] [Algebra ℂ K]

def valJet (d : ℕ) (f : K[X]) (p : P1) (i : ℕ) : K :=
  ∑ j ∈ range (d+1), f.coeff j * algebraMap ℂ K (jet d p i j)

def valMeasurement (r : ℕ) (f : K[X]) (c : ℕ → ℂ) (j : ℕ) : K :=
  ∑ i ∈ range (r+1), f.coeff i * algebraMap ℂ K (c (i+j))

def valChart (d : ℕ) (f : K[X]) : P1 → K[X]
  | some z => taylor (algebraMap ℂ K z) f
  | none => reflect d f

variable {f : K[X]} {d D m l i : ℕ}

theorem valChart_degree (hf : f.natDegree ≤ d) (p : P1) :
    (valChart d f p).natDegree ≤ d := by
  cases p with
  | some z => simpa [valChart] using hf
  | none => exact natDegree_reflect_le.trans (max_le le_rfl hf)

theorem valChart_pow (hf : f.natDegree ≤ d) (p : P1) (m : ℕ) :
    valChart (m*d) (f^m) p = (valChart d f p)^m := by
  cases p with
  | some z => simp [valChart, taylor_pow]
  | none =>
    simp only [valChart]
    induction m with
    | zero =>
      rw [pow_zero, pow_zero, Nat.zero_mul]
      ext j
      rw [coeff_reflect]
      cases j <;> simp [revAt_eq_self_of_lt]
    | succ m ih =>
      rw [pow_succ, pow_succ, Nat.succ_mul, reflect_mul _ _ (natDegree_pow_le_of_le m hf) hf, ih]

theorem valChart_coeff (hf : f.natDegree ≤ d) (p : P1) (i : ℕ) :
    (valChart d f p).coeff i = valJet d f p i := by
  cases p with
  | some z =>
    simp only [valChart, valJet, jet]
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hf)]
    rw [map_sum, finsetSum_coeff]
    refine sum_congr rfl fun j _ => ?_
    rw [taylor_mul, taylor_C, coeff_C_mul, ← coeff_map, map_taylor, Polynomial.map_pow,
      map_X]
  | none =>
    rw [valChart, coeff_reflect, valJet]
    by_cases hi : i ≤ d
    · rw [revAt_le hi, sum_eq_single_of_mem (d-i) (by simp)]
      · simp [jet, Nat.add_sub_of_le hi]
      · intro j _ hj
        simp [jet, show i+j ≠ d by omega]
    · rw [revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
      refine (sum_eq_zero fun j _ => ?_).symm
      simp [jet, show i+j ≠ d by omega]

theorem valJet_complex (f : ℂ[X]) (hf : f.natDegree ≤ d) (p : P1) (i : ℕ) :
    valJet d f p i = pair (jet d p i) f := by
  simp [valJet, pair_range _ hf]

theorem valJet_pow (hf : f.natDegree ≤ d) (p : P1) (m i : ℕ) :
    valJet (m*d) (f^m) p i = ((valChart d f p)^m).coeff i := by
  rw [← valChart_pow hf, valChart_coeff (natDegree_pow_le_of_le m hf)]

theorem valJet_nonneg (v : Valuation K Γ) (hc : ∀ a : ℂ, v (algebraMap ℂ K a) ≤ 1)
    (hf : ∀ j, v (f.coeff j) ≤ 1) (d : ℕ) (p : P1) (i : ℕ) :
    v (valJet d f p i) ≤ 1 := by
  refine v.map_sum_le (fun j _ => ?_)
  rw [map_mul]
  exact (mul_le_mul_of_nonneg (hf j) (hc _) zero_le zero_le).trans_eq (one_mul _)

theorem window_below_order {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hr : ((m*d : ℕ) : ℝ) ≤ (1-ρ)*D) (hD : (d : ℝ)^2 ≤ ρ*D)
    (hi : i*D < d*l) (hi' : 0 < i) : m*i+d < l := by
  have hd : 0 < d := Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt hi)
  have h₁ : D < d*l := (Nat.le_mul_of_pos_left D hi').trans_lt hi
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have h₂ : (D:ℝ) < d*l := by exact_mod_cast h₁
  have h₃ : (i:ℝ)*D < d*l := by exact_mod_cast hi
  have h₄ := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) i)
  push_cast at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₃.le (sub_nonneg.mpr hρ')
  have h₆ := hD.trans_lt (mul_lt_mul_of_pos_left h₂ hρ)
  have h₇ : (m:ℝ)*i+d < l := by
    apply lt_of_mul_lt_mul_left _ hp.le
    nlinarith only [h₄,h₅,h₆]
  exact_mod_cast h₇

/-- Once the low jets of the power are bounded, the two-sided window suffices.
The constant term requires no degree slack. -/
theorem valJet_initial (v : Valuation K Γ) (hv : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1)
    {b : Γ} {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hr : ((m*d : ℕ) : ℝ) ≤ (1-ρ)*D) (hD : (d : ℝ)^2 ≤ ρ*D)
    (hm : 0 < m) (hf : f.natDegree ≤ d) (p : P1)
    (hb : ∀ h < l, v (valJet (m*d) (f^m) p h) ≤ b)
    (hi : i*D < d*l) : v (valJet d f p i)^m ≤ b := by
  simp_rw [valJet_pow hf] at hb
  rw [← valChart_coeff hf]
  by_cases hi0 : i = 0
  · subst i
    have hl : 0 < l := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hi)
    have he : ((valChart d f p)^m).coeff 0 = ((valChart d f p).coeff 0)^m :=
      map_pow constantCoeff _ _
    rw [← map_pow, ← he]
    exact hb 0 hl
  by_cases hz : (valChart d f p).coeff i = 0
  · rw [hz, map_zero, zero_pow hm.ne']
    exact zero_le
  obtain ⟨h,_,_,hh,hw⟩ := coefficient_window v hv (m := m) (valChart_degree hf p) hz
  exact hw.trans (hb h (hh.trans_lt (window_below_order hρ hρ' hr hD hi (Nat.pos_of_ne_zero hi0))))

end SpechtRankExponents
