module

public import SpechtRankExponents.WindowGap

/-! Windows of large coefficients for arbitrary ordered value groups
in residue characteristic zero. -/
@[expose] public section
noncomputable section
open Polynomial
open scoped Classical

namespace SpechtRankExponents

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {P : K[X]} {d m i h : ℕ}

namespace Window

theorem of_maximizer {N : ℕ} {t A : Γ} {l r : ℕ} (hP : Face v N t P A l r)
    (hN : N ≠ 0) (ht : 0 < t) (hd : P.natDegree ≤ d)
    (hh : weight v N t (P^m) h = A^m) (hdir : t^h ≤ t^(m*i)) :
    h ≤ m*d ∧ v (P.coeff i)^m ≤ v ((P^m).coeff h) := by
  have hn : (P^m).coeff h ≠ 0 := by
    intro hz
    rw [weight, hz, map_zero, zero_pow hN, zero_mul] at hh
    exact (pow_pos hP.pos m).ne hh
  refine ⟨(le_natDegree_of_ne_zero hn).trans (natDegree_pow_le_of_le m hd),?_⟩
  rw [← scale_le hN ht h]
  calc
    _ ≤ (v (P.coeff i)^m)^N * t^(m*i) := mul_le_mul_of_nonneg_left hdir zero_le
    _ = (weight v N t P i)^m := by
      rw [weight, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm m N,
        Nat.mul_comm m i]
    _ ≤ A^m := pow_le_pow_left₀ zero_le (hP.bound i) m
    _ = _ := hh.symm

theorem t_le_one {N : ℕ} {t A : Γ} {l r : ℕ} (hP : Face v N t P A l r)
    (hN : N ≠ 0) (ht : 0 < t) (hli : l ≤ i)
    (hsmall : ∀ j ≤ i, v (P.coeff j) < 1) (hunit : ∃ q, 1 ≤ v (P.coeff q)) :
    t ≤ 1 := by
  obtain ⟨q,hq⟩ := hunit
  have hiq : i < q := lt_of_not_ge fun h => (hsmall _ h).not_ge hq
  by_contra! h
  have he : weight v N t P l < weight v N t P q :=
    (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ ((hsmall _ hli).trans_le hq) zero_le hN)
      (pow_pos ht l)).trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.le (hli.trans hiq.le)) zero_le)
  exact he.not_ge ((hP.bound _).trans_eq hP.left.symm)

end Window

open Window

/-- Every nonzero coefficient gives a coefficient of the power in a two-sided
window, with no rank or discreteness assumption on the value group. -/
theorem coefficient_window (v : Valuation K Γ) (hv : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1)
    {P : K[X]} {d m i : ℕ} (hd : P.natDegree ≤ d) (hi : P.coeff i ≠ 0) :
    ∃ h : ℕ, h ≤ m*d ∧ m*i ≤ h+d ∧ h ≤ m*i+d ∧ v (P.coeff i)^m ≤ v ((P^m).coeff h) := by
  rcases lt_or_ge i P.natDegree with hdeg | hdeg
  · obtain ⟨t,A,ht,hA,hb,hL,hR⟩ := supporting_weight v hd hi hdeg
    have hN := (Nat.factorial_pos d).ne'
    obtain ⟨l,r,hl,hr,hP⟩ := face_of_bound hN hA hb hL hR
    obtain ⟨j,h,hj,hh,hgap,hj',hh'⟩ := hP.bracket hN ht hv hl hr.le m
    rcases le_total t 1 with hw | hw
    · obtain ⟨hdeg',hv'⟩ := of_maximizer hP hN ht hd hh' (pow_le_pow_of_le_one zero_le hw hh)
      exact ⟨h,hdeg',by omega,by omega,hv'⟩
    · obtain ⟨hdeg',hv'⟩ := of_maximizer hP hN ht hd hj' (pow_le_pow_right₀ hw hj)
      exact ⟨j,hdeg',by omega,by omega,hv'⟩
  · refine ⟨m*i,Nat.mul_le_mul_left m ((le_natDegree_of_ne_zero hi).trans hd),
      Nat.le_add_right _ _, Nat.le_add_right _ _, ?_⟩
    rw [coeff_pow_of_natDegree_le hdeg, map_pow]

/-- If the reduction starts after the specified index, the window may
be taken to the right. No bound on the later coefficients is required. -/
theorem coefficient_window_right (v : Valuation K Γ) (hv : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1)
    {P : K[X]} {d m i : ℕ} (hd : P.natDegree ≤ d) (hi : P.coeff i ≠ 0)
    (hsmall : ∀ j ≤ i, v (P.coeff j) < 1) (hunit : ∃ q, 1 ≤ v (P.coeff q)) :
    ∃ h : ℕ, h ≤ m*d ∧ m*i ≤ h ∧ h ≤ m*i+d ∧ v (P.coeff i)^m ≤ v ((P^m).coeff h) := by
  have hdeg : i < P.natDegree := by
    obtain ⟨q,hq⟩ := hunit
    have hq' : P.coeff q ≠ 0 := v.pos_iff.mp (zero_lt_one.trans_le hq)
    exact lt_of_not_ge fun h => (hsmall _ ((le_natDegree_of_ne_zero hq').trans h)).not_ge hq
  obtain ⟨t,A,ht,hA,hb,hL,hR⟩ := supporting_weight v hd hi hdeg
  have hN := (Nat.factorial_pos d).ne'
  obtain ⟨l,r,hl,hr,hP⟩ := face_of_bound hN hA hb hL hR
  obtain ⟨j,h,hj,hh,hgap,_,hh'⟩ := hP.bracket hN ht hv hl hr.le m
  have hw := t_le_one hP hN ht hl hsmall hunit
  obtain ⟨hdeg',hv'⟩ := of_maximizer hP hN ht hd hh' (pow_le_pow_of_le_one zero_le hw hh)
  exact ⟨h,hdeg',hh,by omega,hv'⟩

end SpechtRankExponents
