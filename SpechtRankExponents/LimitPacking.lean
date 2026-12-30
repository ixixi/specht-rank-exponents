module
public import SpechtRankExponents.LimitEnvelope
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Fitting a fixed block with slack and using a growing block as a test. -/
@[expose] public section
noncomputable section
open Filter Topology Real
namespace SpechtRankExponents.Block

variable {α s x y : ℝ} {n d i : ℕ} {N D K : ℕ → ℕ}

structure Regime (α s : ℝ) (N D K : ℕ → ℕ) : Prop where
  pos : 0 < α
  stable : α ≤ 1/3
  left : 0 ≤ s
  right : s ≤ 1
  large : Tendsto N atTop atTop
  density : Tendsto (fun l => (D l:ℝ) / N l) atTop (𝓝 (α/2))
  order : Tendsto (fun l => (K l:ℝ) / N l) atTop (𝓝 (s*α/2))
  valid : ∀ᶠ l in atTop, 0 < D l ∧ 6*D l ≤ N l ∧ K l ≤ D l

theorem Regime.large_real (h : Regime α s N D K) :
    Tendsto (fun l => (N l:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp h.large

theorem Regime.large_pos (h : Regime α s N D K) : ∀ᶠ l in atTop, 0 < (N l:ℝ) :=
  h.large_real.eventually (eventually_gt_atTop _)

theorem Regime.log_small (h : Regime α s N D K) :
    Tendsto (fun l => logb 2 ((D l:ℝ)+1) / N l) atTop (𝓝 0) := by
  have hu : Tendsto (fun l => logb 2 (N l) / (N l:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp
      h.large_real
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Eventually.of_forall (fun l => div_nonneg
      (logb_nonneg (by norm_num) (by simp)) (by positivity))
  · filter_upwards [h.valid,h.large_pos] with l hval hN
    refine div_le_div_of_nonneg_right
      ((logb_le_logb (by norm_num) (by positivity) hN).mpr ?_) hN.le
    exact_mod_cast (show D l+1 ≤ N l by omega)

theorem Regime.pack (h : Regime α s N D K) (hx : Fits α s n d i x)
    (hy : 0 < y) (hyx : y < x) :
    ∀ᶠ l in atTop, ∀ m : ℕ, m = ⌊y * (N l:ℝ)⌋₊ →
      0 < m ∧ m*d + 2*d ≤ D l ∧ m*(n-6*d) ≤ N l - 6*D l ∧
      (s ≠ 0 → m*i+d ≤ K l) := by
  let M := fun l => ⌊y * (N l:ℝ)⌋₊
  have hf : Tendsto (fun l => (M l:ℝ)/N l) atTop (𝓝 y) :=
    (tendsto_nat_floor_mul_div_atTop hy.le).comp h.large_real
  have hc (a : ℝ) : Tendsto (fun l => a / (N l:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h.large_real
  have hm : ∀ᶠ l in atTop, 0 < M l :=
    ((tendsto_nat_floor_mul_atTop y hy).comp h.large).eventually (eventually_gt_atTop 0)
  have hcount : ∀ᶠ l in atTop, M l*d+2*d ≤ D l := by
    have hd : (0:ℝ) < d := by exact_mod_cast hx.degree
    have hlt : y*d + 0 < α/2 := by
      rw [add_zero]
      exact (mul_lt_mul_of_pos_right hyx hd).trans_le hx.count
    filter_upwards [h.large_pos, ((hf.mul_const (d:ℝ)).add (hc (2*d))).eventually_lt h.density hlt]
      with l hN hle
    change (M l:ℝ) / N l * d + 2*d / N l < (D l:ℝ)/N l at hle
    rw [div_mul_eq_mul_div,← add_div,div_lt_div_iff_of_pos_right hN] at hle
    exact_mod_cast hle.le
  have hsp : ∀ᶠ l in atTop, M l*(n-6*d) ≤ N l-6*D l := by
    rcases hx.stable.eq_or_lt with he | he
    · simp [he]
    have hg : (0:ℝ) < n-6*(d:ℝ) := sub_pos.mpr (by exact_mod_cast he)
    have hlt : y*(n-6*(d:ℝ)) + 6*(α/2) < 1 := by
      linarith [mul_lt_mul_of_pos_right hyx hg, hx.spare]
    have hz := ((hf.mul_const (n-6*(d:ℝ))).add
      (h.density.const_mul 6)).eventually_lt tendsto_const_nhds hlt
    filter_upwards [h.large_pos,hz] with l hN hle
    change (M l:ℝ)/N l * (n-6*(d:ℝ)) + 6*((D l:ℝ)/N l) < 1 at hle
    rw [div_mul_eq_mul_div,← mul_div_assoc,← add_div,div_lt_iff₀ hN,one_mul] at hle
    have hr : (M l:ℝ)*(↑(n-6*d:ℕ):ℝ) + 6*D l ≤ N l := by
      rw [Nat.cast_sub he.le]
      push_cast
      exact hle.le
    have ht : M l*(n-6*d)+6*D l ≤ N l := by exact_mod_cast hr
    omega
  have ho : ∀ᶠ l in atTop, s ≠ 0 → M l*i+d ≤ K l := by
    by_cases hzero : s = 0
    · simp [hzero]
    have hlt : y*i + 0 < s*α/2 := by
      rw [add_zero]
      by_cases hi : i = 0
      · have hs := lt_of_le_of_ne h.left (Ne.symm hzero)
        have ha := h.pos
        rw [hi,Nat.cast_zero,mul_zero]
        positivity
      exact (mul_lt_mul_of_pos_right hyx (by exact_mod_cast Nat.pos_of_ne_zero hi)).trans_le hx.order
    filter_upwards [h.large_pos, ((hf.mul_const (i:ℝ)).add (hc d)).eventually_lt h.order hlt]
      with l hN hle _
    change (M l:ℝ) / N l * i + d / N l < (K l:ℝ)/N l at hle
    rw [div_mul_eq_mul_div,← add_div,div_lt_div_iff_of_pos_right hN] at hle
    exact_mod_cast hle.le
  filter_upwards [hm,hcount,hsp,ho] with l hm' hc' hsp' ho' m hme
  subst m
  exact ⟨hm',hc',hsp',ho'⟩

/-- At the face only exact-face blocks are tested. For s=0 only order zero
is tested. These two provisos are needed for the upper bound. -/
theorem Regime.self_test (h : Regime α s N D K)
    (hface : α = 1/3 → ∀ᶠ l in atTop, N l = 6*D l)
    (hzero : s = 0 → ∀ᶠ l in atTop, K l = 0)
    (hy : 0 < y) (hy' : y < 1) :
    ∀ᶠ l in atTop, ∀ i ≤ K l, Fits α s (N l) (D l) i (y / N l) := by
  have hd := (h.density.const_mul y).eventually_lt tendsto_const_nhds
    (mul_lt_of_lt_one_left (half_pos h.pos) hy')
  have hsp : ∀ᶠ l in atTop, y / N l * (N l-6*(D l:ℝ)) ≤ 1-3*α := by
    rcases h.stable.eq_or_lt with he | he
    · filter_upwards [hface he] with l hl
      rw [he,hl]
      push_cast
      simp
    have hlt : y*(1-6*(α/2)) < 1-3*α := by
      nlinarith [mul_lt_of_lt_one_left (show 0 < 1-3*α by linarith) hy']
    filter_upwards [h.large_pos,((tendsto_const_nhds.sub
      (h.density.const_mul 6)).const_mul y).eventually_lt tendsto_const_nhds hlt]
      with l hN hl
    change y*(1-6*((D l:ℝ)/N l)) < 1-3*α at hl
    rw [div_mul_eq_mul_div]
    field_simp at hl ⊢
    linarith
  have ho : ∀ᶠ l in atTop, y / N l * K l ≤ s*α/2 := by
    rcases h.left.eq_or_lt with he | he
    · filter_upwards [hzero he.symm] with l hl
      simp [hl,← he]
    have hp := h.pos
    filter_upwards [(h.order.const_mul y).eventually_lt tendsto_const_nhds
        (mul_lt_of_lt_one_left (show 0 < s*α/2 by positivity) hy')] with l hl
    change y*((K l:ℝ)/N l) < _ at hl
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact hl.le
  filter_upwards [h.valid,h.large_pos,hd,hsp,ho] with l hv hp hd' hs' ho' i hi
  refine ⟨hv.1,hv.2.1,hi.trans hv.2.2,div_pos hy hp,?_,hs',?_⟩
  · rw [div_mul_eq_mul_div,mul_div_assoc]
    exact hd'.le
  · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (div_pos hy hp).le).trans ho'

end SpechtRankExponents.Block
