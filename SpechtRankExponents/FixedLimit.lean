module
public import SpechtRankExponents.FixedLower
public import SpechtRankExponents.FixedPacking
public import SpechtRankExponents.Common
public import SpechtRankExponents.LimitUniform

/-! Uniform variation at one spectral point. The only limit inputs are the
initial Taylor prices. The test block is fixed before the ambient index. -/
@[expose] public section
noncomputable section
open Filter Topology Real SpechtRankSeparation
namespace SpechtRankExponents.Block

variable {α ε δ ρ : ℝ} {N t : ℕ → ℕ} {φ : Point}

theorem choose_slack (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ 3*ρ < 1 ∧ 1 < (1+ε)*(1-3*ρ) := by
  refine ⟨ε/(6*(1+ε)),by positivity,?_,?_⟩
  · field_simp
    linarith
  · field_simp
    nlinarith

theorem select_test_block (hα : 0 < α) (hα' : α ≤ 1/3) (hp : ∀ p, PointLimit φ α p)
    (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hρ' : 3*ρ < 1) :
    ∃ n d : ℕ, Fits α 1 n d 0 ((1-ρ)/n) ∧
      1/(d:ℝ) < δ ∧ ⌊1/ρ⌋₊ * logb 2 ((d:ℝ)+1) / n < ε ∧
      GridApprox φ (envelope φ α) n (2*d) ε := by
  obtain ⟨A,D,hs,hface⟩ := canonical_sizes hα hα'
  have he : half (fun l => 2*D l) = D := by funext l; simp [half]
  have hreg := hs.full_cut.regime
  rw [he] at hreg
  have htest := hreg.self_test (y := 1-ρ) (fun ha => .of_forall (hface ha))
    (fun h => (one_ne_zero h).elim) (by linarith) (by linarith)
  have hd : Tendsto (fun l => (D l:ℝ)) atTop atTop := by
    have h := hs.half_large
    rw [he] at h
    exact tendsto_natCast_atTop_atTop.comp h
  have hδ' : Tendsto (fun l => 1/(D l:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  have hf := hreg.log_small.const_mul (⌊1/ρ⌋₊:ℝ)
  rw [mul_zero] at hf
  obtain ⟨l,ht,hg,hsmall,hl⟩ := (htest.and ((hs.uniform hp hε).and
    ((hδ'.eventually_lt_const hδ).and (hf.eventually_lt_const hε)))).exists
  exact ⟨A l,D l,ht 0 (Nat.zero_le _),hsmall,by rwa [mul_div_assoc],hg⟩

theorem price_ratio {N t m n : ℕ} {c : ℕ → ℂ}
    (φ : Point) (hN : 0 < N) (hm : 0 < m) (hn : 0 < n)
    (hv : 3*t ≤ N) (hc : ∃ i ≤ t/2, c i ≠ 0) (hε : 0 < ε)
    (hr : (N:ℝ) < (1+ε)*(m:ℝ)*n) :
    formLog φ N t c / m / n ≤ formLog φ N t c / N + ε := by
  obtain ⟨hl,hu⟩ := formLog_bounds φ hv hc
  have hN' : (0:ℝ) < N := by positivity
  have he : formLog φ N t c / N ≤ 1 := (div_le_one hN').mpr hu
  have hn' : (0:ℝ) < n := by positivity
  have hm' : (0:ℝ) < m := by positivity
  calc
    _ ≤ (1+ε) * (formLog φ N t c / N) := by
      apply (div_le_iff₀ hn').mpr
      apply (div_le_iff₀ hm').mpr
      have ht := mul_le_mul_of_nonneg_right hr.le (div_nonneg hl hN'.le)
      rw [mul_div_cancel₀ _ hN'.ne'] at ht
      linarith
    _ ≤ _ := by nlinarith

theorem Sizes.fixed_lower (hs : Sizes α N t) (hp : ∀ p, PointLimit φ α p) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      jetCost (envelope φ α) (t l/2) c ≤ formLog φ (N l) (t l) c / N l + 4*ε := by
  have hb := profile hs.pos hs.stable hp
  obtain ⟨δ,hδ,hu⟩ := hb.uniform hε
  obtain ⟨ρ,hρ,hρ',hr⟩ := choose_slack hε
  obtain ⟨n,d,hx,hδ',hf,hgrid⟩ := select_test_block hs.pos hs.stable hp hε hδ hρ hρ'
  obtain ⟨D₀,h⟩ := fixed_block_bound hρ (by linarith) hx.degree hx.stable
  have hn : 0 < n := by have := hx.degree; have := hx.stable; omega
  filter_upwards [hs.fixed_pack hρ hρ' hr hx,hs.half_large.eventually (eventually_ge_atTop D₀),
    hs.valid,hs.half_pos] with l hpack hD hv hD' c hc
  obtain ⟨m,r,s,hm,hmd,hN,ht,hrem,hrate⟩ := hpack
  have hb' := h _ _ m r s hD hD' hm hmd hN ht hrem hv φ c hc
  have hc' := hgrid.cost_lower hb hx.degree hδ' hu hD' hb'
  rw [add_div] at hc'
  linarith [price_ratio φ (by omega) hm hn hv hc hε hrate]

theorem Sizes.fixed_estimate (hs : Sizes α N t) (hp : ∀ p, PointLimit φ α p) :
    FixedEstimate φ (envelope φ α) N t := by
  intro ε hε
  have he : 0 < ε/5 := by positivity
  have hb := profile hs.pos hs.stable hp
  filter_upwards [hs.fixed_lower hp he,hs.uniform hp he,hs.valid,hs.half_pos,
    (logb_nat_small.comp hs.large).eventually_lt_const he] with l hl hg hv hd hs' c hc
  have hu := hg.upper hb hv (by omega) hd hc
  have hlog : logb 2 (t l/2:ℕ) / (N l:ℝ) ≤ logb 2 (N l) / (N l:ℝ) := by
    have hN : 0 < N l := by omega
    exact div_le_div_of_nonneg_right
      ((logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr
        (by exact_mod_cast (show t l/2 ≤ N l by omega))) (by positivity)
  change logb 2 (N l) / (N l:ℝ) < ε/5 at hs'
  exact abs_lt.mpr ⟨by linarith [hl c hc],by linarith⟩

end SpechtRankExponents.Block
