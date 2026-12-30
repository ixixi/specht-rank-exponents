module
public import SpechtRankExponents.LimitExceptional
public import SpechtRankExponents.Threshold

/-! Stable sizes with both parities, and their grids of Taylor orders. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Filter Topology Real
namespace SpechtRankExponents.Block

variable {α s : ℝ} {N t K : ℕ → ℕ}

structure Sizes (α : ℝ) (N t : ℕ → ℕ) : Prop where
  pos : 0 < α
  stable : α ≤ 1/3
  large : Tendsto N atTop atTop
  density : Tendsto (fun l => (t l:ℝ) / N l) atTop (𝓝 α)
  valid : ∀ᶠ l in atTop, 3*t l ≤ N l

def half (t : ℕ → ℕ) := fun l => t l / 2

def frac (t K : ℕ → ℕ) := fun l => (K l:ℝ) / (t l/2:ℕ)

structure Cut (α s : ℝ) (N t K : ℕ → ℕ) : Prop extends Sizes α N t where
  range : s ∈ Set.Icc (0:ℝ) 1
  index : ∀ᶠ l in atTop, K l ≤ t l/2
  order : Tendsto (frac t K) atTop (𝓝 s)

theorem Sizes.subseq (h : Sizes α N t) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    Sizes α (N ∘ u) (t ∘ u) :=
  ⟨h.pos,h.stable,h.large.comp hu,h.density.comp hu,hu.eventually h.valid⟩

theorem Sizes.large_real (h : Sizes α N t) :
    Tendsto (fun l => (N l:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp h.large

theorem Sizes.large_pos (h : Sizes α N t) : ∀ᶠ l in atTop, 0 < (N l:ℝ) :=
  h.large_real.eventually (eventually_gt_atTop _)

theorem Sizes.half_density (h : Sizes α N t) :
    Tendsto (fun l => (half t l:ℝ) / N l) atTop (𝓝 (α/2)) := by
  have hc : Tendsto (fun l => 1 / (N l:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h.large_real
  have hl := (h.density.div_const 2).sub hc
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (h.density.div_const 2) ?_ ?_
  · filter_upwards [h.large_pos] with l hn
    rw [div_right_comm, ← sub_div, div_le_div_iff_of_pos_right hn]
    have h' : (t l:ℝ) ≤ 2*(half t l:ℝ)+1 := by
      exact_mod_cast (show t l ≤ 2*half t l+1 by unfold half; omega)
    linarith
  · filter_upwards [h.large_pos] with l hn
    rw [div_right_comm (t l:ℝ), div_le_div_iff_of_pos_right hn]
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      (by exact_mod_cast (show half t l * 2 ≤ t l by unfold half; omega))

theorem Sizes.half_large (h : Sizes α N t) : Tendsto (half t) atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine (h.half_density.pos_mul_atTop (half_pos h.pos) h.large_real).congr' ?_
  filter_upwards [h.large_pos] with l hn using div_mul_cancel₀ _ hn.ne'

theorem Sizes.half_pos (h : Sizes α N t) : ∀ᶠ l in atTop, 0 < t l / 2 :=
  h.half_large.eventually (eventually_gt_atTop 0)

theorem Sizes.log_small (h : Sizes α N t) :
    Tendsto (fun l => logb 2 ((t l/2:ℕ)+1) / N l) atTop (𝓝 0) := by
  have hh : Regime α 0 N (half t) (fun _ => 0) := by
    refine ⟨h.pos,h.stable,le_rfl,zero_le_one,h.large,h.half_density,?_,?_⟩
    · simp
    · filter_upwards [h.half_pos,h.valid] with l hp hv
      unfold half
      omega
  exact hh.log_small

theorem Sizes.floor_cut (h : Sizes α N t) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Cut α s N t (fun l => ⌊s*(t l/2:ℕ)⌋₊) := by
  refine ⟨h,hs,Eventually.of_forall ?_,?_⟩
  · intro l
    have := Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg (t l/2)) hs.2)
    simpa using this
  · exact (tendsto_nat_floor_mul_div_atTop hs.1).comp
      (tendsto_natCast_atTop_atTop.comp h.half_large)

theorem Sizes.zero_cut (h : Sizes α N t) : Cut α 0 N t (fun _ => 0) := by
  exact ⟨h,⟨le_rfl,zero_le_one⟩,Eventually.of_forall (fun _ => Nat.zero_le _),by unfold frac; simp⟩

theorem Sizes.full_cut (h : Sizes α N t) : Cut α 1 N t (half t) := by
  unfold half; simpa using h.floor_cut (s := 1) ⟨zero_le_one,le_rfl⟩

theorem Cut.regime (h : Cut α s N t K) : Regime α s N (half t) K := by
  refine ⟨h.pos,h.stable,h.range.1,h.range.2,h.large,h.half_density,?_,?_⟩
  · rw [mul_div_assoc]
    refine (h.order.mul h.half_density).congr' ?_
    filter_upwards [h.half_pos] with l hp
    have hn : (0:ℝ) < (t l/2:ℕ) := by exact_mod_cast hp
    unfold frac half
    rw [← mul_div_assoc,div_mul_cancel₀ _ hn.ne']
  · filter_upwards [h.half_pos,h.valid,h.index] with l hp hv hi
    unfold half
    omega

theorem canonical_sizes (ha : 0 < α) (ha' : α ≤ 1/3) :
    ∃ N D : ℕ → ℕ, Sizes α N (fun l => 2*D l) ∧ (α = 1/3 → ∀ l, N l = 6*D l) := by
  let N : ℕ → ℕ := fun l => 6*l
  let D : ℕ → ℕ := fun l => ⌊α/2 * (N l:ℝ)⌋₊
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono
    (fun l => show l ≤ N l by unfold N; omega) tendsto_id
  refine ⟨N,D,⟨ha,ha',hN,?_,?_⟩,?_⟩
  · have hh : Tendsto (fun l => (D l:ℝ) / N l) atTop (𝓝 (α/2)) :=
      (tendsto_nat_floor_mul_div_atTop (half_pos ha).le).comp
        (tendsto_natCast_atTop_atTop.comp hN)
    simpa [Function.comp_def,← mul_div_assoc] using hh.const_mul 2
  · refine Eventually.of_forall fun l => ?_
    have hd : (D l:ℝ) ≤ α/2 * (N l:ℝ) := Nat.floor_le (by positivity)
    have ht : (6:ℝ)* D l ≤ N l := by
      nlinarith [mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ) (N l))]
    have : 6*D l ≤ N l := by exact_mod_cast ht
    omega
  · intro he l
    unfold D N
    rw [he,show (1/3:ℝ)/2 * ↑(6*l:ℕ) = l by push_cast; ring,Nat.floor_natCast]

end SpechtRankExponents.Block
