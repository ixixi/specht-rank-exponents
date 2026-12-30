module

public import SpechtRankExponents.Growth
public import SpechtRankExponents.GrowthDefs
public import SpechtRankExponents.MinimalSelection

/-! Filling the homogeneous pieces after division by the common factor. -/
@[expose] public section
noncomputable section
open Polynomial Finset Module
namespace SpechtRankExponents

variable {ι : Type*} {J : Finset ι} {k : ι → ℕ} {A : ι → ℂ[X]} {j : ℕ}

theorem mem_generated_of_mul {i : ι} {q : ℂ[X]} (hi : i ∈ J)
    (hq : q.natDegree ≤ j - k i) : A i * q ∈ generated J k A j := by
  have hs : (degreeLE ℂ ↑(j - k i : ℕ)).map (LinearMap.mul ℂ ℂ[X] (A i)) ≤
      generated J k A j := le_iSup₂_of_le i hi le_rfl
  exact hs ⟨q, growth_mem_degreeLE.mpr hq, rfl⟩

theorem generated_le_degreeLE (hA : ∀ i ∈ J, (A i).natDegree ≤ k i ∧ k i ≤ j) :
    generated J k A j ≤ degreeLE ℂ j := by
  refine iSup₂_le fun i hi => ?_
  rintro _ ⟨f, hf, rfl⟩
  apply growth_mem_degreeLE.mpr
  obtain ⟨ha, hk⟩ := hA i hi
  have hq := growth_mem_degreeLE.mp hf
  change (A i * f).natDegree ≤ j
  exact natDegree_mul_le.trans (by omega)

theorem generated_nextPiece_le (h : ∀ i ∈ J, k i ≤ j) :
    nextPiece (generated J k A j) ≤ generated J k A (j + 1) := by
  refine sup_le (iSup₂_le fun i hi => ?_)
    (Submodule.map_le_iff_le_comap.mpr (iSup₂_le fun i hi => ?_))
  · rintro _ ⟨q, hq, rfl⟩
    exact mem_generated_of_mul hi (q := q) ((growth_mem_degreeLE.mp hq).trans (by omega))
  · rintro _ ⟨q, hq, rfl⟩
    change X * (A i * q) ∈ generated J k A (j + 1)
    rw [mul_left_comm]
    have hk := h i hi
    have hd := growth_mem_degreeLE.mp hq
    apply mem_generated_of_mul hi
    exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)

/-- The affine part of the gcd has degree zero, and some generator has
no factor at infinity. Both conclusions persist in every higher degree. -/
theorem generated_coprime (hJ : J.Nonempty)
    (hA : ∀ i ∈ J, A i ≠ 0 ∧ (A i).natDegree ≤ k i ∧ k i ≤ j)
    (hzero : familyGcdDegree k A J = 0) :
    (∃ p ∈ generated J k A j, p ≠ 0 ∧ p.natDegree = j) ∧
    (∀ q : ℂ[X], (∀ p ∈ generated J k A j, q ∣ p) → q.natDegree = 0) := by
  simp only [familyGcdDegree, dite_eq_left hJ] at hzero
  obtain ⟨i, hi, he⟩ := exists_mem_eq_inf' hJ (fun i => k i - (A i).natDegree)
  obtain ⟨ha, hd, hk⟩ := hA i hi
  rw [he] at hzero
  refine ⟨⟨A i * X ^ (j - k i), mem_generated_of_mul hi (by rw [natDegree_X_pow]),
    mul_ne_zero ha (pow_ne_zero _ X_ne_zero), ?_⟩, ?_⟩
  · rw [natDegree_mul_X_pow _ ha]
    omega
  intro q hq
  have hdiv : q ∣ J.gcd A := by
    apply Finset.dvd_gcd
    intro l hl
    apply hq
    simpa using mem_generated_of_mul (k := k) (j := j) (A := A) (q := 1) hl (by simp)
  have hg : J.gcd A ≠ 0 := fun h => ha (gcd_eq_zero_iff.mp h i hi)
  have hdq := natDegree_le_of_dvd hdiv hg
  omega

/-- If the initial codimension does not exceed the available number of
steps and the family has no common homogeneous factor, the final degree
piece contains every form. -/
theorem degreeLE_le_generated (J : Finset ι) (k : ι → ℕ) (A : ι → ℂ[X]) (j c : ℕ)
    (hJ : J.Nonempty)
    (hA : ∀ i ∈ J, A i ≠ 0 ∧ (A i).natDegree ≤ k i ∧ k i ≤ j)
    (hzero : familyGcdDegree k A J = 0) (hj : j ≤ c)
    (hrank : j + 1 ≤ finrank ℂ (generated J k A j) + (c - j)) :
    degreeLE ℂ c ≤ generated J k A c := by
  have ha (n : ℕ) (hn : j ≤ n) (i : ι) (hi : i ∈ J) :
      A i ≠ 0 ∧ (A i).natDegree ≤ k i ∧ k i ≤ n :=
    ⟨(hA i hi).1, (hA i hi).2.1, (hA i hi).2.2.trans hn⟩
  exact degreeLE_le_of_growth (generated J k A) j c
    (fun n hn => generated_le_degreeLE fun i hi => (ha n hn i hi).2)
    (fun n hn => (generated_coprime hJ (ha n hn) hzero).1)
    (fun n hn => (generated_coprime hJ (ha n hn) hzero).2)
    (fun n hn => generated_nextPiece_le fun i hi => (ha n hn i hi).2.2)
    hj hrank

end SpechtRankExponents
