module
public import SpechtRankExponents.LimitComplete

/-! Uniformity in the choice of the representative and direction
of every jet, even when both vary with the sizes. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Filter Topology Real
namespace SpechtRankExponents.Block

variable {α s ε : ℝ} {N t K : ℕ → ℕ} {p : P1} {a b c d : ℂ} {n r k : ℕ}

def framedLog (φ : Point) (n r : ℕ) (a b c d : ℂ) (k : ℕ) :=
  logb 2 (initialPrice (φ.price n r) (framedJet n r a b c d) k)

theorem framed_log_diff (φ : Point) (h : IsFrame p a b c d) (hv : 3*r ≤ n) (hk : k ≤ r/2) :
    |framedLog φ n r a b c d k - headLog φ n r p k| ≤ logb 2 ((r/2:ℕ)+1) := by
  obtain ⟨hl,hu⟩ := h.standard_price φ n hk
  have hx := zero_lt_one.trans_le (head_one_le φ hv p k)
  have hy := pos_of_mul_pos_right (hx.trans_le hu) (Nat.cast_nonneg _)
  have hz : (0:ℝ) < (↑(k+1:ℕ):ℝ) := by positivity
  have h₁ := (logb_le_logb (by norm_num : (1:ℝ)<2) hy (mul_pos hz hx)).mpr hl
  have h₂ := (logb_le_logb (by norm_num : (1:ℝ)<2) hx (mul_pos hz hy)).mpr hu
  rw [logb_mul hz.ne' hx.ne'] at h₁
  rw [logb_mul hz.ne' hy.ne'] at h₂
  have he : logb 2 (↑(k+1:ℕ)) ≤ logb 2 ((r/2:ℕ)+1) :=
    (logb_le_logb (by norm_num) hz (by positivity)).mpr (by exact_mod_cast Nat.succ_le_succ hk)
  unfold framedLog headLog
  rw [abs_le]
  constructor <;> linarith

theorem Sizes.frame_grid (φ : Point) (h : Sizes α N t) (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ (p : P1) (a b c d : ℂ), IsFrame p a b c d →
      ∀ k ≤ t l/2, |framedLog φ (N l) (t l) a b c d k / N l -
        envelope φ α p ((k:ℝ)/(t l/2:ℕ))| < ε := by
  have he' := _root_.half_pos he
  filter_upwards [h.grid φ he', h.log_small.eventually_lt_const he', h.valid] with
    l hg hl hv p a b c d hf k hk
  have hd := div_le_div_of_nonneg_right (framed_log_diff φ hf hv hk) (Nat.cast_nonneg (N l))
  rw [← abs_of_nonneg (Nat.cast_nonneg (N l) : (0:ℝ) ≤ _)] at hd
  rw [← abs_div,sub_div,abs_of_nonneg (Nat.cast_nonneg (N l) : (0:ℝ) ≤ _)] at hd
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hd.trans_lt hl) (hg p k hk)).trans_eq
    (add_halves ε))

theorem Cut.frame_limit (φ : Point) (h : Cut α s N t K)
    {A B C D : ℕ → ℂ} (hf : ∀ᶠ l in atTop, IsFrame p (A l) (B l) (C l) (D l)) :
    Tendsto (fun l => framedLog φ (N l) (t l) (A l) (B l) (C l) (D l) (K l) / N l)
      atTop (𝓝 (envelope φ α p s)) := by
  have hx := point_limit φ α p h
  have h₁ := hx.sub h.log_small
  have h₂ := hx.add h.log_small
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [hf,h.valid,h.index] with l hfl hv hk
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [(abs_le.mp (framed_log_diff φ hfl hv hk)).1]
  · filter_upwards [hf,h.valid,h.index] with l hfl hv hk
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [(abs_le.mp (framed_log_diff φ hfl hv hk)).2]

end SpechtRankExponents.Block
