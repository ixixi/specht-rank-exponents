module
public import SpechtRankExponents.LimitRound

/-! All stable sequences for positive lengths, and evaluation away from
the two roots of the auxiliary factors. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Filter Topology Real
open scoped Classical
namespace SpechtRankExponents.Block

variable {α s x : ℝ} {N t K U D J : ℕ → ℕ} {φ : Point} {p : P1}

theorem Sizes.with_extra (h : Sizes α N t) {A B : ℕ → ℕ}
    (ha : Tendsto (fun l => (A l:ℝ)/N l) atTop (𝓝 x))
    (he : ∀ᶠ l in atTop, A l ≤ B l ∧ B l ≤ A l + 4 + 4*excess α (N l) (t l)) :
    Tendsto (fun l => (B l:ℝ)/N l) atTop (𝓝 x) := by
  have hc : Tendsto (fun l => 4/(N l:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h.large_real
  have hu := (ha.add hc).add (h.excess_small.const_mul 4)
  rw [mul_zero,add_zero,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hu ?_ ?_
  · filter_upwards [he] with l hl using
      div_le_div_of_nonneg_right (by exact_mod_cast hl.1) (by positivity)
  · filter_upwards [he] with l hl
    rw [← mul_div_assoc, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hl.2) (by positivity)

theorem Sizes.size_ratio (h : Sizes α N t) :
    Tendsto (fun l => (N l:ℝ)/N l) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.large_pos] with l hl using (div_self hl.ne').symm

theorem Cut.rounded (h : Cut α s N t K) (φ : Point) (p : P1) :
    ∃ U D J : ℕ → ℕ, ∀ᶠ l in atTop, Round φ α p (N l) (t l) (K l) (U l) (D l) (J l) := by
  have hh (l : ℕ) : ∃ u d j, 3*t l ≤ N l → 0 < t l/2 → K l ≤ t l/2 →
      Round φ α p (N l) (t l) (K l) u d j := by
    by_cases hv : 3*t l ≤ N l ∧ 0 < t l/2 ∧ K l ≤ t l/2
    · obtain ⟨u,d,j,hr⟩ := round_exists φ α p hv.1 hv.2.1 hv.2.2
      exact ⟨u,d,j,fun _ _ _ => hr⟩
    · exact ⟨0,0,0,fun h₁ h₂ h₃ => (hv ⟨h₁,h₂,h₃⟩).elim⟩
  choose U D J hj using hh
  refine ⟨U,D,J,?_⟩
  filter_upwards [h.valid,h.half_pos,h.index] with l hv hp hi using hj l hv hp hi

theorem Cut.regime_round (h : Cut α s N t K)
    (hr : ∀ᶠ l in atTop, Round φ α p (N l) (t l) (K l) (U l) (D l) (J l)) :
    Regime α s U D J ∧ Tendsto (fun l => (U l:ℝ)/N l) atTop (𝓝 1) := by
  have hu : Tendsto (fun l => (U l:ℝ)/N l) atTop (𝓝 1) :=
    h.with_extra h.size_ratio (hr.mono fun _ hl => hl.size)
  have hd : Tendsto (fun l => (D l:ℝ)/N l) atTop (𝓝 (α/2)) := by
    apply h.with_extra h.half_density
    filter_upwards [hr] with l hl
    have := hl.degree
    unfold half
    omega
  have hj : Tendsto (fun l => (J l:ℝ)/N l) atTop (𝓝 (s*α/2)) := by
    apply h.with_extra h.regime.order
    filter_upwards [hr] with l hl
    have := hl.shift
    omega
  have hdv {A : ℕ → ℕ} {v : ℝ} (ha : Tendsto (fun l => (A l:ℝ)/N l) atTop (𝓝 v)) :
      Tendsto (fun l => (A l:ℝ)/U l) atTop (𝓝 v) := by
    have he := ha.div hu one_ne_zero
    rw [div_one] at he
    refine he.congr' ?_
    filter_upwards [h.large_pos] with l hn using div_div_div_cancel_right₀ hn.ne' _ _
  refine ⟨⟨h.pos,h.stable,h.range.1,h.range.2,?_,hdv hd,hdv hj,?_⟩,hu⟩
  · exact tendsto_atTop_mono' _ (hr.mono fun _ hl => hl.size.1) h.large
  · filter_upwards [hr,h.half_pos] with l hl hp using
      ⟨hp.trans_le hl.degree.1,hl.stable,hl.order⟩

theorem Cut.upper_round (h : Cut α s N t K) (φ : Point) (p : P1)
    (hzero : s = 0 → (∀ᶠ l in atTop, K l = 0) ∧ p ≠ none ∧ p ≠ some (-1/4))
    {a : ℝ} (ha : envelope φ α p s < a) :
    ∀ᶠ l in atTop, headLog φ (N l) (t l) p (K l) / N l < a := by
  obtain ⟨U,D,J,hr⟩ := h.rounded φ p
  obtain ⟨hh,hu⟩ := h.regime_round hr
  have hface (he : α = 1/3) := hr.mono (fun _ hl => hl.face he)
  have hz (he : s = 0) : ∀ᶠ l in atTop, J l = 0 := by
    obtain ⟨hk,hp,hq⟩ := hzero he
    filter_upwards [hr,hk] with l hl hkl using hl.zero hkl (.inl hp) (.inl hq)
  have hlim := hh.limit φ p (fun _ => window_at φ p) hface hz
  have ht := ((logb_nat_small.comp h.large).const_mul 2).add (hlim.mul hu)
  rw [mul_zero,zero_add,mul_one] at ht
  filter_upwards [hr,hh.large_pos,ht.eventually_lt_const ha] with l hl hup hlt
  simp only [Function.comp_apply] at hlt
  rw [div_mul_div_cancel₀ hup.ne',← mul_div_assoc,← add_div] at hlt
  exact (div_le_div_of_nonneg_right hl.cost (Nat.cast_nonneg _)).trans_lt hlt

theorem Cut.positive (h : Cut α s N t K) (φ : Point) (p : P1) (hs : 0 < s) :
    Tendsto (fun l => headLog φ (N l) (t l) p (K l) / N l)
      atTop (𝓝 (envelope φ α p s)) :=
  tendsto_order.mpr ⟨fun _ => h.lower φ p, fun _ =>
    h.upper_round φ p (fun he => (hs.ne' he).elim)⟩

theorem Sizes.evaluation (h : Sizes α N t) (φ : Point) (p : P1)
    (hp : p ≠ none) (hq : p ≠ some (-1/4)) :
    Tendsto (fun l => headLog φ (N l) (t l) p 0 / N l)
      atTop (𝓝 (envelope φ α p 0)) :=
  tendsto_order.mpr ⟨fun _ => h.zero_cut.lower φ p,fun _ =>
    h.zero_cut.upper_round φ p (fun _ => ⟨Eventually.of_forall (fun _ => rfl),hp,hq⟩)⟩

end SpechtRankExponents.Block
