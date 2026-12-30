module

public import SpechtRankExponents.RisingMoments
public import SpechtRankExponents.JetKernel

/-! A finite coefficient gap for a polynomial with few distinct nonzero roots. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents

variable {A F H : ℂ[X]} {i d : ℕ}

/-- The multiplier A need only vanish at each nonzero root of F. -/
theorem euler_multiple (hF : F ≠ 0) (hA : A ≠ 0)
    (h : ∀ z, F.IsRoot z → z = 0 ∨ A.IsRoot z) :
    ∃ H : ℂ[X], H.natDegree ≤ A.natDegree ∧ A * (X * derivative F) = H * F := by
  by_cases hd : derivative F = 0
  · exact ⟨0, by simp, by simp [hd]⟩
  have hn := mul_ne_zero hA (mul_ne_zero X_ne_zero hd)
  have hdiv : F ∣ A * (X * derivative F) := by
    rw [IsAlgClosed.dvd_iff_roots_le_roots hF hn, Multiset.le_iff_count]
    intro z
    simp only [count_roots, rootMultiplicity_mul hn,
      rootMultiplicity_mul (mul_ne_zero X_ne_zero hd)]
    have hder := rootMultiplicity_sub_one_le_derivative_rootMultiplicity F z
    by_cases hroot : F.IsRoot z
    · rcases h z hroot with rfl | hz
      · have hx := (rootMultiplicity_pos (X_ne_zero (R := ℂ)) (x := 0)).mpr (by simp)
        omega
      · have ha := (rootMultiplicity_pos hA).mpr hz
        omega
    · rw [rootMultiplicity_eq_zero hroot]
      exact Nat.zero_le _
  obtain ⟨H,hH⟩ := hdiv
  refine ⟨H,?_,hH.trans (mul_comm _ _)⟩
  have hH' : H ≠ 0 := by rintro rfl; simp [hH] at hn
  have he := congrArg natDegree hH
  rw [natDegree_mul hF hH', natDegree_mul hA (mul_ne_zero X_ne_zero hd),
    natDegree_X_mul hd, natDegree_derivative] at he
  have := derivative_ne_zero.mp hd
  omega

private theorem coeff_after_gap (hA : A.natDegree ≤ d)
    (h : ∀ j < i, i ≤ j+d → F.coeff j = 0) :
    (A * F).coeff i = A.coeff 0 * F.coeff i := by
  rw [coeff_mul, sum_eq_single_of_mem (0,i) (by simp)]
  rintro ⟨a,b⟩ hab hne
  simp only [mem_antidiagonal] at hab
  have ha : a ≠ 0 := by
    rintro rfl
    simp_all
  by_cases hd : a ≤ d
  · rw [h b (by omega) (by omega), mul_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < a by omega), zero_mul]

private theorem isolated_index (he : A * (X * derivative F) = H * F)
    (hH : H.natDegree ≤ A.natDegree) (hi : F.coeff i ≠ 0)
    (h : ∀ j < i, i ≤ j+A.natDegree → F.coeff j = 0) :
    A.coeff 0 * i = H.coeff 0 := by
  have he' := congrArg (fun p : ℂ[X] => p.coeff i) he
  have h' : ∀ j < i, i ≤ j+A.natDegree → (X * derivative F).coeff j = 0 := by
    intro j hj hd
    rw [euler_coeff, h j hj hd, zero_mul]
  change (A * (X * derivative F)).coeff i = (H * F).coeff i at he'
  rw [coeff_after_gap le_rfl h', coeff_after_gap hH h, euler_coeff, mul_comm (F.coeff i),
    ← mul_assoc] at he'
  exact mul_right_cancel₀ hi he'

/-- A gap of length deg A cannot precede a new nonzero coefficient. -/
theorem no_gap_after_first (hF : F ≠ 0) (hA : A.coeff 0 ≠ 0)
    (h : ∀ z, F.IsRoot z → z = 0 ∨ A.IsRoot z)
    (hi : F.natTrailingDegree < i) (hi' : F.coeff i ≠ 0) :
    ∃ j < i, i ≤ j+A.natDegree ∧ F.coeff j ≠ 0 := by
  have hA' : A ≠ 0 := by rintro rfl; simp at hA
  obtain ⟨H,hH,he⟩ := euler_multiple hF hA' h
  have ht := isolated_index he hH (coeff_natTrailingDegree_ne_zero.mpr hF)
    (fun _ hj _ => coeff_eq_zero_of_lt_natTrailingDegree hj)
  by_contra! hgap
  have heq := mul_left_cancel₀ hA (ht.trans (isolated_index he hH hi' hgap).symm)
  exact hi.ne (by exact_mod_cast heq)

/-- An interval of zero coefficients ending at J reaches beyond the support
when the interval has length at least deg A and F starts no later than J. -/
theorem gap_ends_support {J n : ℕ} (hF : F ≠ 0) (hA : A.coeff 0 ≠ 0)
    (h : ∀ z, F.IsRoot z → z = 0 ∨ A.IsRoot z) (ht : F.natTrailingDegree ≤ J)
    (hn : A.natDegree ≤ n) (hgap : ∀ j ≤ J, J < j+n → F.coeff j = 0) :
    F.natDegree + n ≤ J := by
  have hzero (i : ℕ) (hi : J < i+n) : F.coeff i = 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hle : i ≤ J
      · exact hgap i hle hi
      by_contra hne
      obtain ⟨j,hj,hij,hj'⟩ := no_gap_after_first hF hA h (by omega) hne
      exact hj' (ih j hj (by omega))
  by_contra! hlt
  have hv := hzero _ hlt
  rw [coeff_natDegree] at hv
  exact leadingCoeff_ne_zero.mpr hF hv

end SpechtRankExponents
