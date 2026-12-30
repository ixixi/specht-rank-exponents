module

public import SpechtRankExponents.ValJets
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-! The hypotheses on values of constants in multiplicative notation. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

theorem window_nat_unit (v : Valuation K Γ)
    [CharZero (IsLocalRing.ResidueField v.valuationSubring)] (n : ℕ) (hn : n ≠ 0) :
    v (n : K) = 1 := by
  have hn' : IsLocalRing.residue v.valuationSubring (n : v.valuationSubring) ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr hn
  rw [Ne, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff] at hn'
  have hle := (v.mem_valuationSubring_iff _).mp (n : v.valuationSubring).property
  simpa using le_antisymm hle (le_of_not_gt hn')

theorem coefficient_window_residue (v : Valuation K Γ)
    [CharZero (IsLocalRing.ResidueField v.valuationSubring)]
    {P : K[X]} {d m i : ℕ} (hd : P.natDegree ≤ d) (hi : P.coeff i ≠ 0) :
    ∃ h : ℕ, h ≤ m*d ∧ m*i ≤ h+d ∧ h ≤ m*i+d ∧ v (P.coeff i)^m ≤ v ((P^m).coeff h) :=
  coefficient_window v (window_nat_unit v) hd hi

theorem coefficient_window_residue_right (v : Valuation K Γ)
    [CharZero (IsLocalRing.ResidueField v.valuationSubring)]
    {P : K[X]} {d m i : ℕ} (hd : P.natDegree ≤ d) (hi : P.coeff i ≠ 0)
    (hsmall : ∀ j ≤ i, v (P.coeff j) < 1) (hunit : ∃ q, 1 ≤ v (P.coeff q)) :
    ∃ h : ℕ, h ≤ m*d ∧ m*i ≤ h ∧ h ≤ m*i+d ∧ v (P.coeff i)^m ≤ v ((P^m).coeff h) :=
  coefficient_window_right v (window_nat_unit v) hd hi hsmall hunit

variable [Algebra ℂ K]

theorem val_complex_eq_one (v : Valuation K Γ) (hc : ∀ a : ℂ, v (algebraMap ℂ K a) ≤ 1)
    {a : ℂ} (ha : a ≠ 0) : v (algebraMap ℂ K a) = 1 := by
  apply le_antisymm (hc _)
  have h := hc a⁻¹
  rw [map_inv₀, map_inv₀, inv_le_one₀ (v.pos_iff.mpr ((_root_.map_ne_zero _).mpr ha))] at h
  exact h

theorem val_complex_nat_unit (v : Valuation K Γ) (hc : ∀ a : ℂ, v (algebraMap ℂ K a) ≤ 1)
    (n : ℕ) (hn : n ≠ 0) : v (n : K) = 1 := by
  rw [← map_natCast (algebraMap ℂ K)]
  exact val_complex_eq_one v hc (Nat.cast_ne_zero.mpr hn)

end SpechtRankExponents
