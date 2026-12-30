module
public import SpechtRankExponents.ProfileConcavityTop
public import SpechtRankExponents.MixedPriceBlock
public import Mathlib.Analysis.Convex.Slope

/-! Concavity at a fixed spectral point. The remainder occupies one block
and contributes a vanishing fraction both to the cost and to the order. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Filter Topology Real
namespace SpechtRankExponents.Block

variable {α s t θ : ℝ} {N D K L : ℕ → ℕ}

theorem Sizes.repeat_even (h : Sizes α N (fun j => 2*D j)) :
    Sizes α (fun j => (D j+1)*N j) (fun j => 2*((D j+1)*D j)) := by
  refine ⟨h.pos,h.stable,tendsto_atTop_mono (fun j => ?_) h.large,?_,?_⟩
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · refine h.density.congr' (Eventually.of_forall fun j => ?_)
    dsimp only
    rw [mul_left_comm 2,Nat.cast_mul (D j+1),Nat.cast_mul (D j+1),
      mul_div_mul_left _ _ (by positivity)]
  · filter_upwards [h.valid] with j hj
    rw [mul_left_comm 2,mul_left_comm 3]
    exact Nat.mul_le_mul_left _ hj

/-- The two mixing weights, normalized by the number of blocks including
the remainder. -/
theorem mixed_weights (hD : Tendsto D atTop atTop) (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun j => (⌊θ*(D j:ℝ)⌋₊:ℝ) / ((D j:ℝ)+1)) atTop (𝓝 θ) ∧
    Tendsto (fun j => ((D j - ⌊θ*(D j:ℝ)⌋₊ : ℕ):ℝ) / ((D j:ℝ)+1))
      atTop (𝓝 (1-θ)) := by
  have hr : Tendsto (fun j => (D j:ℝ) / ((D j:ℝ)+1)) atTop (𝓝 1) := by
    have hz := (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hD)
    rw [sub_zero] at hz
    refine hz.congr' (Eventually.of_forall fun j => ?_)
    simp only [Function.comp_apply]
    rw [one_sub_div (by positivity)]
    ring
  have h₁ : Tendsto (fun j => (⌊θ*(D j:ℝ)⌋₊:ℝ) / ((D j:ℝ)+1)) atTop (𝓝 θ) := by
    have ht := ((tendsto_nat_floor_mul_div_atTop hθ.1).comp
      (tendsto_natCast_atTop_atTop.comp hD)).mul hr
    rw [mul_one] at ht
    refine ht.congr' ?_
    filter_upwards [hD.eventually (eventually_gt_atTop 0)] with j hj
    exact div_mul_div_cancel₀ (by positivity : (D j:ℝ) ≠ 0)
  refine ⟨h₁,(hr.sub h₁).congr' (Eventually.of_forall fun j => ?_)⟩
  have hu : ⌊θ*(D j:ℝ)⌋₊ ≤ D j := by
    simpa using Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg (D j)) hθ.2)
  dsimp only
  rw [Nat.cast_sub hu,sub_div]

/-- Combine two orders on the same sequence of even blocks. -/
theorem Cut.mixed (hs : Cut α s N (fun j => 2*D j) K)
    (ht : Cut α t N (fun j => 2*D j) L) (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    Cut α (θ*s+(1-θ)*t) (fun j => (D j+1)*N j) (fun j => 2*((D j+1)*D j))
      (fun j => ⌊θ*(D j:ℝ)⌋₊ * K j + (D j - ⌊θ*(D j:ℝ)⌋₊) * L j + D j) := by
  have hh (a : ℕ) : 2*a/2 = a := by omega
  have hD : Tendsto D atTop atTop := by
    rw [← show half (fun j => 2*D j) = D from funext (fun j => hh _)]
    exact hs.half_large
  refine ⟨hs.repeat_even,?_,?_,?_⟩
  · exact convex_Icc (𝕜 := ℝ) 0 1 hs.range ht.range hθ.1 (sub_nonneg.mpr hθ.2)
      (add_sub_cancel _ _)
  · filter_upwards [hs.index,ht.index] with j hk hl
    simp only [hh] at hk hl ⊢
    have hu : ⌊θ*(D j:ℝ)⌋₊ ≤ D j := by
      simpa using Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg (D j)) hθ.2)
    refine (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ hk)
      (Nat.mul_le_mul_left _ hl)) _).trans_eq ?_
    rw [← add_mul,Nat.add_sub_of_le hu,Nat.succ_mul]
  · obtain ⟨ha,hb⟩ := mixed_weights hD hθ
    have hf := ((ha.mul hs.order).add (hb.mul ht.order)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hD)
    rw [add_zero] at hf
    refine hf.congr' ?_
    filter_upwards [hD.eventually (eventually_gt_atTop 0)] with j hj
    simp only [frac,hh,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Function.comp_apply]
    rw [div_mul_div_comm,div_mul_div_comm,← add_div,
      ← mul_div_mul_right (1:ℝ) _ (by positivity : (D j:ℝ) ≠ 0),one_mul,← add_div]

/-- Mixing two prefix maxima costs only the fee of a single small block
after normalization. -/
theorem envelope_concave (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) (p : P1) :
    ConcaveOn ℝ (Set.Icc 0 1) (envelope φ α p) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro s hs t ht θ β hθ hβ he
  obtain ⟨N,D,h,_⟩ := canonical_sizes ha ha'
  have hh (a : ℕ) : 2*a/2 = a := by omega
  have hD : Tendsto D atTop atTop := by
    rw [← show half (fun j => 2*D j) = D from funext (fun j => hh _)]
    exact h.half_large
  have hc : θ ∈ Set.Icc (0:ℝ) 1 := ⟨hθ,by linarith⟩
  obtain ⟨hwa,hwb⟩ := mixed_weights hD hc
  have hs' := h.floor_cut hs
  have ht' := h.floor_cut ht
  have hlim := point_limit φ α p
  have hl := ((hwa.mul (hlim hs')).add (hwb.mul (hlim ht'))).sub h.log_small
  rw [sub_zero] at hl
  rw [show β = 1 - θ by linarith]
  refine le_of_tendsto_of_tendsto hl (hlim (hs'.mixed ht' hc)) ?_
  filter_upwards [h.valid,h.half_pos,hs'.index,ht'.index,(h.floor_cut hc).index]
    with j hn hd hk hl' hu
  simp only [hh] at hd hk hl' hu ⊢
  have hm := mixed_head φ p (n := N j) (by omega) hd hu hk hl'
  have hdiv := div_le_div_of_nonneg_right hm (Nat.cast_nonneg ((D j+1)*N j) (α := ℝ))
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hdiv
  rw [div_mul_div_comm,div_mul_div_comm,← add_div,
    ← mul_div_mul_left _ (N j:ℝ) (by positivity : (D j:ℝ)+1 ≠ 0),← sub_div]
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using hdiv

/-- A profile increases strictly up to and including its first top value. -/
theorem envelope_strictMonoOn (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) (p : P1) :
    StrictMonoOn (envelope φ α p) (Set.Icc 0 (firstTop φ α p)) := by
  intro x hx y hy hxy
  have ht := firstTop_mem φ ha ha' p
  have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans ht.2⟩
  have hy' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hy.1,hy.2.trans ht.2⟩
  rcases hy.2.eq_or_lt with he | hlt
  · rw [he,envelope_firstTop φ ha ha' p]
    exact (envelope_lt_iff_lt_firstTop φ ha ha' p hx').mpr (hxy.trans_eq he)
  have hv := (envelope_lt_iff_lt_firstTop φ ha ha' p hy').mpr hlt
  rw [← envelope_firstTop φ ha ha' p] at hv
  exact (envelope_concave φ ha ha' p).strictMonoOn ht hlt hv
    ⟨hx',hxy.le⟩ ⟨hy',le_rfl⟩ hxy

end SpechtRankExponents.Block
