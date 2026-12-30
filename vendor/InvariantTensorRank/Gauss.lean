module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

/-! Weighted Gauss extension for arbitrary totally ordered value groups. -/

namespace InvariantTensorRank
open Polynomial
noncomputable section

variable {R Γ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation R Γ) (c : Γ)

/-- Maximum of the weighted coefficients. -/
def gauss (p : Polynomial R) : Γ :=
  (Finset.range (p.natDegree + 1)).sup' ⟨0, by simp⟩ fun i => v (p.coeff i) * c ^ i

theorem le_gauss (p : Polynomial R) (i : ℕ) : v (p.coeff i) * c ^ i ≤ gauss v c p := by
  by_cases hi : i ≤ p.natDegree
  · exact Finset.le_sup' (fun j => v (p.coeff j) * c ^ j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi), map_zero, zero_mul]
  exact zero_le

theorem gauss_le {p : Polynomial R} {B : Γ} (h : ∀ i, v (p.coeff i) * c ^ i ≤ B) :
    gauss v c p ≤ B :=
  Finset.sup'_le _ _ (fun i _ => h i)

theorem gauss_min (p : Polynomial R) :
    ∃ i, gauss v c p = v (p.coeff i) * c ^ i ∧
      ∀ j < i, v (p.coeff j) * c ^ j < gauss v c p := by
  classical
  have h : ∃ i, gauss v c p = v (p.coeff i) * c ^ i := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
      (s := Finset.range (p.natDegree + 1)) ⟨0, by simp⟩ (fun j => v (p.coeff j) * c ^ j)
    exact ⟨i, hi⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun j hj =>
    lt_of_le_of_ne (le_gauss v c p j) (Ne.symm (Nat.find_min h hj))⟩

theorem gauss_monomial (n : ℕ) (b : R) :
    gauss v c (monomial n b) = v b * c ^ n := by
  apply le_antisymm
  · apply gauss_le
    intro i
    rw [coeff_monomial]
    split_ifs with h
    · exact h ▸ le_rfl
    · rw [map_zero, zero_mul]; exact zero_le
  · simpa using le_gauss v c (monomial n b) n

theorem gauss_add (p q : Polynomial R) :
    gauss v c (p + q) ≤ max (gauss v c p) (gauss v c q) := by
  apply gauss_le
  intro i
  rw [coeff_add]
  refine (mul_le_mul_of_nonneg_right (v.map_add _ _) zero_le).trans ?_
  rcases le_total (v (p.coeff i)) (v (q.coeff i)) with h | h
  · rw [max_eq_right h]; exact le_max_of_le_right (le_gauss ..)
  · rw [max_eq_left h]; exact le_max_of_le_left (le_gauss ..)

theorem gauss_mul (hc : 0 < c) (p q : Polynomial R) :
    gauss v c (p * q) = gauss v c p * gauss v c q := by
  have term (a b : ℕ) :
      v (p.coeff a * q.coeff b) * c ^ (a + b) =
      (v (p.coeff a) * c ^ a) * (v (q.coeff b) * c ^ b) := by
    rw [map_mul, pow_add, mul_mul_mul_comm]
  apply le_antisymm
  · apply gauss_le
    intro k
    rw [coeff_mul]
    let F := Finset.antidiagonal k
    have hF : F.Nonempty := ⟨(k,0), by simp [F]⟩
    obtain ⟨⟨a,b⟩, hab, hmax⟩ := Finset.exists_max_image F
      (fun x => v (p.coeff x.1 * q.coeff x.2)) hF
    refine (mul_le_mul_of_nonneg_right (v.map_sum_le hmax) zero_le).trans ?_
    change v (p.coeff a * q.coeff b) * c ^ k ≤ _
    have eq : a + b = k := Finset.mem_antidiagonal.mp hab
    rw [← eq, term]
    exact mul_le_mul' (le_gauss ..) (le_gauss ..)
  · by_cases hp : gauss v c p = 0
    · rw [hp, zero_mul]; exact zero_le
    by_cases hq : gauss v c q = 0
    · rw [hq, mul_zero]; exact zero_le
    obtain ⟨i, hi, hi'⟩ := gauss_min v c p
    obtain ⟨j, hj, hj'⟩ := gauss_min v c q
    apply le_trans _ (le_gauss v c (p * q) (i + j))
    rw [coeff_mul, v.map_sum_eq_of_lt (j := (i,j)) (by simp)]
    · rw [hi, hj]; exact (term i j).symm.le
    rintro ⟨a,b⟩ hab
    simp only [Finset.mem_sdiff, Finset.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq] at hab
    change v (p.coeff a * q.coeff b) < v (p.coeff i * q.coeff j)
    apply lt_of_mul_lt_mul_right _ (pow_pos hc (i+j)).le
    rw [term i j, ← hab.1, term a b, ← hi, ← hj]
    by_cases ha : a < i
    · exact (mul_le_mul_of_nonneg_left (le_gauss _ _ _ _) zero_le).trans_lt
        (mul_lt_mul_of_pos_right (hi' a ha) (zero_lt_iff.mpr hq))
    · exact (mul_le_mul_of_nonneg_right (le_gauss _ _ _ _) zero_le).trans_lt
        (mul_lt_mul_of_pos_left (hj' b (by omega)) (zero_lt_iff.mpr hp))

/-- The Gauss valuation on one polynomial variable. -/
def gaussValuation (hc : 0 < c) : Valuation (Polynomial R) Γ where
  toFun := gauss v c
  map_zero' := by simpa using gauss_monomial v c 0 0
  map_one' := by simpa using gauss_monomial v c 0 1
  map_mul' := gauss_mul v c hc
  map_add_le_max' := gauss_add v c

end
end InvariantTensorRank
