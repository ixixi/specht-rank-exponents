module

public import SpechtRankExponents.FiniteRow

/-! Contracting the coordinate arrays of a tensor power. -/
@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace SpechtRankExponents.MatrixTest

variable {W K Γ : Type} [Fintype W] [Field K] [Algebra ℂ K]
  [LinearOrderedCommGroupWithZero Γ] {d m : ℕ}

def series (z : Fin (d+1) → K) : K[X] :=
  ∑ j, C (z j) * X^j.val

omit [Algebra ℂ K] in
theorem series_degree (z : Fin (d+1) → K) : (series z).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ i.isLt)

omit [Algebra ℂ K] in
theorem series_coeff (z : Fin (d+1) → K) (i : Fin (d+1)) :
    (series z).coeff i.val = z i := by
  simp [series,finsetSum_coeff,coeff_C_mul,coeff_X_pow,Fin.val_inj]

theorem series_jet (z : Fin (d+1) → K) (p : P1) (i : ℕ) :
    valJet d (series z) p i =
      ∑ j : Fin (d+1), z j * algebraMap ℂ K (jet d p i j) := by
  unfold valJet
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [series_coeff]

def mask (d m h : ℕ) : Packet (Fin (d+1)) (Fin m) :=
  fun b => if ∑ a, (b a).val = h then 1 else 0

def probe (d m : ℕ) (c : ℕ → ℂ) (q : ℕ) : Packet (Fin (d+1)) (Fin m) :=
  fun b => c ((∑ a, (b a).val) + q)

theorem power_mask (z : Fin (d+1) → K) (m h : ℕ) :
    ((series z)^m).coeff h = test (algebraMap ℂ K) (fun _ => z) (mask d m h) := by
  have hh : (series z)^m = ∏ _ : Fin m, series z := by simp
  rw [hh]
  unfold series test
  rw [Fintype.prod_sum,finsetSum_coeff]
  refine Finset.sum_bij' (fun b _ => b) (fun b _ => b) (by simp) (by simp) (by simp) (by simp) ?_
  intro b _
  rw [prod_mul_distrib,← map_prod,prod_pow_eq_pow_sum,coeff_C_mul,coeff_X_pow]
  simp [mask,eq_comm (a := h),mul_ite,ite_mul]

theorem power_probe (z : Fin (d+1) → K) (m : ℕ) (c : ℕ → ℂ) (q : ℕ) :
    valMeasurement (m*d) ((series z)^m) c q =
      test (algebraMap ℂ K) (fun _ => z) (probe d m c q) := by
  unfold valMeasurement
  simp_rw [power_mask,test,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  have h : ∑ a, (b a).val ≤ m*d := by
    simpa using sum_le_sum (s := univ) (f := fun i => (b i).val)
      (g := fun _ => d) (fun i _ => Nat.le_of_lt_succ (b i).isLt)
  rw [sum_eq_single (∑ a, (b a).val)]
  · simp [mask,probe,mul_comm]
  · intro i _ hi
    simp [mask,Ne.symm hi]
  · simp [Nat.lt_succ_of_le h]

theorem test_div (z : W → K) (a : K) (u : Packet W (Fin m)) :
    test (algebraMap ℂ K) (fun _ j => z j / a) u =
      test (algebraMap ℂ K) (fun _ => z) u / a^m := by
  simp [test,prod_div_distrib,mul_div_assoc,sum_div]

theorem test_signal (ξ : W → ℂ) (u : Packet W (Fin m)) :
    test (algebraMap ℂ (FieldOf W)) (fun _ => signal ξ) u =
      ∑ r : Fin m → W, (∏ a, algebraMap ℂ (FieldOf W) (ξ (r a))) *
        embed W (coord u r) := by
  unfold test signal coord
  simp only [test,Fintype.prod_sum,map_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro b _
  rw [prod_mul_distrib,map_mul,map_prod,IsScalarTower.algebraMap_apply ℂ (Ring W) (FieldOf W)
    (u b)]
  change embed W (MvPolynomial.C (u b)) * (_ * _) = _
  ring

theorem test_signal_le [Nonempty W] (v : Valuation (FieldOf W) Γ)
    (hv : ∀ p, v (embed W p) ≤ 1) (ξ : W → ℂ) (u : Packet W (Fin m)) :
    ∃ r, v (test (algebraMap ℂ (FieldOf W)) (fun _ => signal ξ) u) ≤
      v (embed W (coord u r)) := by
  obtain ⟨r,_,hr⟩ := univ.exists_max_image (fun r => v (embed W (coord u r))) univ_nonempty
  refine ⟨r,?_⟩
  rw [test_signal]
  apply v.map_sum_le
  intro t _
  rw [map_mul,map_prod]
  exact (mul_le_of_le_one_left zero_le (prod_le_one fun _ _ =>
    bounded_complex v hv _)).trans (hr t (mem_univ t))

end SpechtRankExponents.MatrixTest
