module

public import SpechtRankExponents.WronEuler
public import SpechtRankExponents.JetSpan
public import Mathlib.Algebra.BigOperators.Intervals

/-! The loss of vanishing order in an Euler Wronskian is triangular
at a finite point and zero at infinity. -/
@[expose] public section
noncomputable section
open Polynomial Finset Matrix
open scoped Classical

namespace SpechtRankExponents

variable {n D : ℕ} {f : Fin n → ℂ[X]}

/-- The sum of row orders. -/
def rowLoss (n : ℕ) : ℕ := ∑ j : Fin n, j.val

theorem rowLoss_twice (n : ℕ) : rowLoss n * 2 = n * (n - 1) := by
  rw [rowLoss, ← sum_range_id_mul_two, ← Fin.sum_univ_eq_sum_range]

theorem rowLoss_le_sq (n : ℕ) : rowLoss n ≤ n ^ 2 := by
  rw [sq]
  have := rowLoss_twice n
  have := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  omega

theorem natDegree_eulerWron (f : Fin n → ℂ[X]) :
    (eulerWron f).natDegree ≤ ∑ j, (f j).natDegree := by
  rw [eulerWron, det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  exact (natDegree_prod_le _ _).trans (sum_le_sum fun i _ => natDegree_eulerPow (σ i).val (f i))

theorem natDegree_eulerWron_le (hf : ∀ j, (f j).natDegree ≤ D) :
    (eulerWron f).natDegree ≤ n * D := by
  refine (natDegree_eulerWron f).trans ?_
  simpa using (sum_le_sum (s := univ) fun j _ => hf j)

theorem eulerWron_finite (z : ℂ) (hw : eulerWron f ≠ 0) :
    ∑ j, (f j).rootMultiplicity z ≤ (eulerWron f).rootMultiplicity z + rowLoss n := by
  let v := fun j => (f j).rootMultiplicity z
  rw [← Nat.sub_le_iff_le_add, le_rootMultiplicity_iff hw, eulerWron, det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have hle : (∑ j, v j) - rowLoss n ≤ ∑ j, (v j - (σ j).val) := by
    rw [Nat.sub_le_iff_le_add]
    have hperm : (∑ j, (σ j).val) = rowLoss n := Equiv.sum_comp σ Fin.val
    rw [← hperm, ← sum_add_distrib]
    exact sum_le_sum fun j _ => by omega
  refine (pow_dvd_pow _ hle).trans ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun j _ =>
    eulerPow_dvd (σ j).val (pow_rootMultiplicity_dvd (f j) z)

theorem eulerWron_infty (hf : ∀ j, (f j).natDegree ≤ D) :
    ∑ j, ordAt D (f j) none ≤ ordAt (n * D) (eulerWron f) none := by
  simp only [ordAt]
  have hd : (∑ j, (D - (f j).natDegree)) = n * D - ∑ j, (f j).natDegree := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => hf i)]
    simp
  rw [hd]
  exact Nat.sub_le_sub_left (natDegree_eulerWron f) _

theorem eulerWron_loss (p : P1) (hf : ∀ j, (f j).natDegree ≤ D) (hw : eulerWron f ≠ 0) :
    ∑ j, ordAt D (f j) p ≤ ordAt (n * D) (eulerWron f) p + rowLoss n := by
  cases p with
  | some z => exact eulerWron_finite z hw
  | none => exact (eulerWron_infty hf).trans (Nat.le_add_right _ _)

end SpechtRankExponents
