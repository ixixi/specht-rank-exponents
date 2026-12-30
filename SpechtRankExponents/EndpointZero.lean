module

public import SpechtRankExponents.LimitCanonical
public import SpechtRankExponents.BoundaryZero
public import SpechtRankSeparation.BoundaryTail

/-! Entropy estimates for every initial length at the coordinate point [1:0]. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Real Filter Topology Finset
namespace SpechtRankExponents.Block

variable {n t k i : ℕ}

theorem origin_price_le (φ : Point) (n : ℕ) (hk : k ≤ t/2) :
    initialPrice (φ.price n t) (harmonicJet n t (some 0)) k ≤ (flagSum n t k : ℝ) := by
  unfold initialPrice
  refine Finset.sup'_le _ _ fun i _ => ?_
  have hi : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
  rw [origin_jet (hi.trans hk)]
  have he : F n t i.val = T n t k (fun j => if j = i.val then 1 else 0) := by
    funext x y z
    simp [T,ite_mul,hi]
  rw [he]
  exact price_flag_le φ n (by omega) _

theorem flag_entropy (hn : 0 < n) (ht : 3*t ≤ n) (hk : k ≤ t/2) :
    (flagSum n t k : ℝ) ≤ exp (n * binEntropy (((t:ℝ) + k) / n)) := by
  have hn' : (0:ℝ) < n := by positivity
  have hu : (t:ℝ) + k ≤ (n:ℝ)/2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show (t+k)*2 ≤ n by omega)
  have hf : flagSum n t k ≤ ∑ j ∈ range (t+k+1), n.choose j := by
    rw [add_assoc,sum_range_add]
    exact Nat.le_add_left _ _
  refine (Nat.cast_le.mpr hf).trans (BoundaryWork.partial_entropy (by positivity) ?_ ?_)
  · rw [div_le_iff₀ hn']
    linarith
  · rw [mul_div_cancel₀ _ hn'.ne',Nat.cast_add]

theorem origin_upper (φ : Point) (hn : 0 < n) (ht : 3*t ≤ n) (hk : k ≤ t/2) :
    headLog φ n t (some 0) k / n ≤ binEntropy (((t:ℝ)+k) / n) / log 2 := by
  have hu := (origin_price_le φ n hk).trans (flag_entropy hn ht hk)
  have hl := log_le_log (zero_lt_one.trans_le (head_one_le φ ht (some 0) k)) hu
  rw [log_exp] at hl
  unfold headLog logb
  rw [div_right_comm]
  refine div_le_div_of_nonneg_right ?_ (log_pos (by norm_num : (1:ℝ)<2)).le
  exact (div_le_iff₀ (by positivity)).mpr (hl.trans_eq (mul_comm _ _))

theorem origin_lower (φ : Point) (hn : 0 < n) (ht : 3*t ≤ n)
    (hl : (n.choose t : ℝ) ≤ 25 * φ.price n t (harmonicJet n t (some 0) 0))
    (hk : k ≤ t/2) :
    (binEntropy ((t:ℝ)/n) - (log n / 2 + 2 + log 25) / n) / log 2 ≤
      headLog φ n t (some 0) k / n := by
  have hp : 0 < φ.price n t (harmonicJet n t (some 0) 0) :=
    zero_lt_one.trans_le (jet_one_le φ ht _ (Nat.zero_le _))
  have hc : 0 < n.choose t := Nat.choose_pos (by omega)
  have hb := log_le_log (by positivity : (0:ℝ) < n.choose t) hl
  rw [log_mul (by norm_num) hp.ne'] at hb
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (jet_head φ ht (some 0) (Nat.zero_le _) hk) (Nat.cast_nonneg _))
  unfold jetLog logb
  rw [div_right_comm (log _) (log 2) (n:ℝ)]
  refine div_le_div_of_nonneg_right ?_ (log_pos (by norm_num : (1:ℝ)<2)).le
  rw [le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
  linarith only [hb,(log_choose_bounds (show 2*t ≤ n by omega)).1,
    log_nat_mono (show t ≤ n by omega)]

variable {α : ℝ} {N T K : ℕ → ℕ}

theorem Cut.origin_squeeze (h : Cut α 0 N T K) (φ : Point)
    (hl : ∀ᶠ l in atTop, ((N l).choose (T l) : ℝ) ≤
      25 * φ.price (N l) (T l) (harmonicJet (N l) (T l) (some 0) 0)) :
    Tendsto (fun l => headLog φ (N l) (T l) (some 0) (K l) / N l) atTop
      (𝓝 (binEntropy α / log 2)) := by
  have hk := h.regime.order
  rw [zero_mul,zero_div] at hk
  have ha : Tendsto (fun l => ((T l:ℝ) + K l) / N l) atTop (𝓝 α) := by
    simpa only [add_zero,← add_div] using h.density.add hk
  have hu := (binEntropy_continuous.continuousAt.tendsto.comp ha).div_const (log 2)
  have hlog : Tendsto (fun l => log (N l) / N l) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h.large_real
  have hsmall : Tendsto (fun l => (log (N l) / 2 + 2 + log 25) / N l) atTop (𝓝 0) := by
    have he : Tendsto (fun l => (2 + log 25) / N l) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h.large_real
    have hx := (hlog.div_const 2).add he
    rw [zero_div, zero_add] at hx
    exact hx.congr' (.of_forall fun l => by dsimp; ring)
  have hd := ((binEntropy_continuous.continuousAt.tendsto.comp h.density).sub hsmall).div_const
    (log 2)
  rw [sub_zero] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hd hu ?_ ?_
  · filter_upwards [h.valid,h.large.eventually (eventually_gt_atTop 0),h.index,hl] with l hv hn hi he
    exact origin_lower φ hn hv he hi
  · filter_upwards [h.valid,h.large.eventually (eventually_gt_atTop 0),h.index] with l hv hn hi
    exact origin_upper φ hn hv hi

theorem Cut.origin_entropy (h : Cut α 0 N T K) (φ : Point) :
    Tendsto (fun l => headLog φ (N l) (T l) (some 0) (K l) / N l) atTop
      (𝓝 (binEntropy α / log 2)) :=
  h.origin_squeeze φ (h.valid.mono fun _ hv => eval_zero_lower φ hv)

theorem envelope_origin (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) :
    envelope φ α (some 0) 0 = binEntropy α / log 2 := by
  obtain ⟨N,D,h,hface⟩ := canonical_sizes ha ha'
  have he := h.canonical_limit φ (some 0) hface (s := 0) ⟨le_rfl,zero_le_one⟩
  simp only [zero_mul,Nat.floor_zero] at he
  exact tendsto_nhds_unique he (h.zero_cut.origin_entropy φ)

theorem Cut.origin (h : Cut α 0 N T K) (φ : Point) :
    Tendsto (fun l => headLog φ (N l) (T l) (some 0) (K l) / N l) atTop
      (𝓝 (envelope φ α (some 0) 0)) := by
  rw [envelope_origin φ h.pos h.stable]
  exact h.origin_entropy φ

end SpechtRankExponents.Block
