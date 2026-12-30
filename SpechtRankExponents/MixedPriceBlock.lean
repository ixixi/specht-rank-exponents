module

public import SpechtRankExponents.MixedPrice
public import SpechtRankExponents.BlockTransfer

/-! Mixed products of two initial maxima in a repeated block. -/
@[expose] public section
noncomputable section
open Finset Real SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents.Block

variable {n d m a b k l : ℕ}

/-- The remainder has the same size as one block. Its order-zero coefficient
bounds every term of the window separately. -/
theorem mixed_head_add (φ : Point) (p : P1)
    (hn : 6*d ≤ n) (hm : 0 < a+b) (hk : k ≤ d) (hl : l ≤ d) :
    (a : ℝ) * headLog φ n (2*d) p k + (b : ℝ) * headLog φ n (2*d) p l -
      (((a+b : ℕ) : ℝ)+1) * logb 2 ((d : ℝ)+1) ≤
      headLog φ ((a+b+1)*n) (2*((a+b+1)*d)) p (a*k + b*l + d) := by
  obtain ⟨i,hi,hi'⟩ := head_realized φ n (2*d) p k
  obtain ⟨j,hj,hj'⟩ := head_realized φ n (2*d) p l
  let w := Fin.append (fun _ : Fin a => (⟨i,by omega⟩ : Fin (d+1)))
    (fun _ : Fin b => (⟨j,by omega⟩ : Fin (d+1)))
  have hw : ∑ u, (w u).val = a*i+b*j := by
    rw [Fin.sum_univ_add]
    simp [w,Fin.append_left,Fin.append_right]
  have hlog : (∑ u, logb 2 (φ.val (jetArray n d p (w u)))) =
      a * headLog φ n (2*d) p k + b * headLog φ n (2*d) p l := by
    rw [hi',hj',Fin.sum_univ_add]
    simp only [w,Fin.append_left,Fin.append_right,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    rfl
  obtain ⟨h,_,_,hu,hpos,_,ht⟩ := mixed_coefficient_transfer φ (jetArray n d p) hm w
    (fun u => (array_independent hn p).ne_zero (w u))
  rw [hw] at hu
  rw [hlog] at ht
  let N := (a+b+1)*n
  let t := 2*((a+b+1)*d)
  have hN : N = (a+b)*n+n := by unfold N; ring
  have hT : t = (a+b)*(2*d)+2*d := by unfold t; ring
  have hNt : 3*t ≤ N := by
    unfold N t
    calc
      _ = (a+b+1)*(6*d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hn
  have hc := coefficient_price φ hN hT (by omega) p (j := 0) (Nat.zero_le _) h
  rw [Nat.add_zero,show (2*d)/2 = d by omega,Nat.cast_add,Nat.cast_one] at hc
  have hh : h ≤ a*k+b*l+d :=
    hu.trans (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ hi)
      (Nat.mul_le_mul_left _ hj)) _)
  have hp := zero_lt_one.trans_le (head_one_le φ hNt p (a*k+b*l+d))
  have hb := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hpos
    (hc.trans (mul_le_mul_of_nonneg_left (price_le_initialPrice _ _ hh) (by positivity)))
  rw [logb_mul (by positivity) hp.ne'] at hb
  change _ ≤ headLog φ N t p (a*k+b*l+d)
  rw [add_mul,one_mul,← sub_sub]
  exact sub_le_iff_le_add'.mpr (ht.trans hb)

/-- A mixture of two prefix maxima, including either zero weight. -/
theorem mixed_head (φ : Point) (p : P1)
    (hn : 6*d ≤ n) (hm : 0 < m) (ha : a ≤ m) (hk : k ≤ d) (hl : l ≤ d) :
    (a : ℝ) * headLog φ n (2*d) p k + ((m-a : ℕ) : ℝ) * headLog φ n (2*d) p l -
      ((m : ℝ)+1) * logb 2 ((d : ℝ)+1) ≤
      headLog φ ((m+1)*n) (2*((m+1)*d)) p (a*k + (m-a)*l + d) := by
  have h := mixed_head_add φ p hn (a := a) (b := m-a) (by omega) hk hl
  rw [Nat.add_sub_of_le ha] at h
  exact h

end SpechtRankExponents.Block
