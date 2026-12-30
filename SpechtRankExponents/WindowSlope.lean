module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Finset.Max

/-! A supporting weight for a prescribed coefficient. Taking factorial powers
clears all denominators without extending the value group. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents.Window

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- We use the multiplicative convention for valuations. -/
def weight (v : Valuation K Γ) (N : ℕ) (t : Γ) (P : K[X]) (j : ℕ) : Γ :=
  v (P.coeff j) ^ N * t ^ j

theorem crossing_eq {x y : Γ} {j q d : ℕ} (hy : 0 < y) (hj : j < q) (hq : q ≤ d) :
    y ^ d.factorial * ((x / y) ^ (d.factorial / (q-j))) ^ (q-j)
      = x ^ d.factorial := by
  have hdiv : (q-j) ∣ d.factorial := Nat.dvd_factorial (by omega) (by omega)
  rw [← pow_mul, Nat.div_mul_cancel hdiv, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hy.ne')]

theorem compare_crossing {x y t : Γ} {j q d : ℕ} (hy : 0 < y)
    (hj : j < q) (hq : q ≤ d) (ht : 0 < t) :
    (y ^ d.factorial * t ^ q ≤ x ^ d.factorial * t ^ j ↔
      t ≤ (x / y) ^ (d.factorial / (q-j))) ∧
    (x ^ d.factorial * t ^ j ≤ y ^ d.factorial * t ^ q ↔
      (x / y) ^ (d.factorial / (q-j)) ≤ t) := by
  have he : y ^ d.factorial * t ^ q =
      y ^ d.factorial * t ^ (q-j) * t ^ j := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj.le]
  have hc := crossing_eq (x := x) hy hj hq
  rw [he, mul_le_mul_iff_left₀ (pow_pos ht _), mul_le_mul_iff_left₀ (pow_pos ht _),
    ← hc, mul_le_mul_iff_right₀ (pow_pos hy _), mul_le_mul_iff_right₀ (pow_pos hy _),
    pow_le_pow_iff_left₀ zero_le zero_le (show q-j ≠ 0 by omega),
    pow_le_pow_iff_left₀ zero_le zero_le (show q-j ≠ 0 by omega)]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem supporting_weight (v : Valuation K Γ) {P : K[X]} {i d : ℕ}
    (hd : P.natDegree ≤ d) (hi : P.coeff i ≠ 0) (hdeg : i < P.natDegree) :
    ∃ (t W : Γ), 0 < t ∧ 0 < W ∧ (∀ j, weight v d.factorial t P j ≤ W) ∧
      (∃ j ≤ i, weight v d.factorial t P j = W) ∧
      ∃ q > i, weight v d.factorial t P q = W := by
  let L := P.support.filter (· ≤ i)
  let R := P.support.filter (i < ·)
  have hL : L.Nonempty := ⟨i, mem_filter.mpr ⟨mem_support_iff.mpr hi, le_rfl⟩⟩
  have hp : P ≠ 0 := by rintro rfl; simp at hi
  have hR : R.Nonempty :=
    ⟨P.natDegree, mem_filter.mpr ⟨mem_support_iff.mpr (by
      rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp), hdeg⟩⟩
  let f := fun j q => (v (P.coeff j) / v (P.coeff q)) ^ (d.factorial / (q-j))
  choose g hg hmin using fun j => exists_min_image R (f j) hR
  obtain ⟨j,hj,hmax⟩ := exists_max_image L (fun k => f k (g k)) hL
  let t := f j (g j)
  have hpos (j : ℕ) (hj : j ∈ P.support) : 0 < v (P.coeff j) :=
    v.pos_iff.mpr (mem_support_iff.mp hj)
  have ht : 0 < t := pow_pos (div_pos (hpos _ (mem_filter.mp hj).1)
    (hpos _ (mem_filter.mp (hg j)).1)) _
  have ha {k q : ℕ} (hk : k ∈ L) (hq : q ∈ R) :
      (weight v d.factorial t P q ≤ weight v d.factorial t P k ↔ t ≤ f k q) ∧
      (weight v d.factorial t P k ≤ weight v d.factorial t P q ↔ f k q ≤ t) :=
    compare_crossing (hpos _ (mem_filter.mp hq).1)
      ((mem_filter.mp hk).2.trans_lt (mem_filter.mp hq).2)
      ((le_natDegree_of_ne_zero (mem_support_iff.mp (mem_filter.mp hq).1)).trans hd) ht
  have hr (q : ℕ) (hq : q ∈ R) :
      weight v d.factorial t P q ≤ weight v d.factorial t P j :=
    (ha hj hq).1.mpr (hmin j q hq)
  refine ⟨t, weight v d.factorial t P j, ht,
    mul_pos (pow_pos (hpos j (mem_filter.mp hj).1) _) (pow_pos ht _), ?_,
    ⟨j, (mem_filter.mp hj).2, rfl⟩, ⟨g j, (mem_filter.mp (hg j)).2,
      le_antisymm (hr _ (hg j)) ((ha hj (hg j)).2.mpr le_rfl)⟩⟩
  intro k
  by_cases hs : k ∈ P.support
  · rcases le_or_gt k i with hk | hk
    · have hk' : k ∈ L := mem_filter.mpr ⟨hs,hk⟩
      exact ((ha hk' (hg k)).2.mpr (hmax k hk')).trans (hr _ (hg k))
    · exact hr k (mem_filter.mpr ⟨hs,hk⟩)
  · simp only [mem_support_iff, not_not] at hs
    rw [weight, hs, map_zero, zero_pow (Nat.factorial_pos d).ne', zero_mul]
    exact zero_le

end SpechtRankExponents.Window
