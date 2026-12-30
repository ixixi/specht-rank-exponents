module
public import SpechtRankExponents.EndpointCurve

/-! At [1:w] with w nonzero, the marked coefficients centred at q=1
give a triangular basis with diagonal (-2w)^i. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Finset Polynomial
open scoped Classical
namespace SpechtRankExponents.Block

variable {N t i j k : ℕ} {w : ℂ}

def curveEntry (t : ℕ) (w : ℂ) (i j : ℕ) :=
  (((X+1)^(t%2) * ((X+1)^2)^(t/2-j) * (-C w * (X+2))^j) * X^j).coeff i

theorem curveEntry_above (t : ℕ) (w : ℂ) (hi : i < j) :
    curveEntry t w i j = 0 := by
  rw [curveEntry,coeff_mul_X_pow',ite_eq_right (not_le.mpr hi)]

theorem curveEntry_diag (t i : ℕ) (w : ℂ) : curveEntry t w i i = (-w*2)^i := by
  rw [curveEntry,coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
  simp

theorem curveEntry_expand (w : ℂ) (hi : i ≤ t/2) (hj : j ≤ t/2) :
    jet t (some 1) i (t-2*j) * w^j =
      ∑ l ∈ range (i+1), curveEntry t w i l * jet (t/2) (some w) l j := by
  let U := (X+1:ℂ[X])^2
  let W := -C w * (X+2) * X
  have he : framePair (some w) U W = (U,C w) := by
    simp only [framePair,U,W,Prod.mk.injEq,true_and]
    ring
  have hx := framePair_expand (some w) U W hj
  rw [he] at hx
  have ht := congrArg (fun P : ℂ[X] => ((X+1)^(t%2)*P).coeff i) hx
  simp only [mul_sum,finsetSum_coeff] at ht
  have hv : jet t (some 1) i (t-2*j) * w^j =
      ((X+1)^(t%2)*(U^(t/2-j)*C w^j)).coeff i := by
    rw [jet,taylor_X_pow,map_one,← mul_assoc,← map_pow,coeff_mul_C]
    unfold U
    rw [← pow_mul,← pow_add,show t%2+2*(t/2-j) = t-2*j by omega]
  rw [hv,ht]
  symm
  refine Eq.trans (sum_subset (range_mono (Nat.succ_le_succ hi)) ?_) ?_
  · intro l _ hl
    rw [mem_range] at hl
    rw [curveEntry_above _ _ (by omega), zero_mul]
  apply sum_congr rfl
  intro l _
  unfold curveEntry W U
  rw [mul_pow (-C w * (X+2)) X, mul_left_comm _ (C _), coeff_C_mul]
  rw [← mul_assoc,← mul_assoc,mul_comm]

theorem curve_span (N : ℕ) (hw : w ≠ 0) (hk : k ≤ t/2) :
    initialSpan (curveJet N t 1 w) k = initialSpan (harmonicJet N t (some w)) k := by
  apply initialSpan_triangular (curveEntry t w)
  · intro i _
    rw [curveEntry_diag]
    exact pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr hw) (by norm_num))
  intro i hi
  funext x y z
  simp only [curveJet,harmonicJet,T,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm (s := range (i+1))]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [curveEntry_expand w (hi.trans hk) (by omega),sum_mul]
  simp only [mul_assoc]

end SpechtRankExponents.Block
