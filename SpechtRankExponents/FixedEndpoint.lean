module
public import SpechtRankExponents.EndpointEvaluation
public import SpechtRankSeparation.BlockEntropy

/-! Sublinear orders at a non-origin point. After marked positions have
been deleted the remaining degree still has density α, even at the face. -/
@[expose] public section
noncomputable section
open Filter Topology Real SpechtRankSeparation
namespace SpechtRankExponents.Block

variable {α : ℝ} {N t K J : ℕ → ℕ}

theorem Cut.short_marks (h : Cut α 0 N t K) (hj : ∀ᶠ l in atTop, J l ≤ 2*K l+1) :
    Tendsto (fun l => (J l:ℝ) / N l) atTop (𝓝 0) := by
  have hk := h.regime.order
  rw [zero_mul,zero_div] at hk
  have ho : Tendsto (fun l => 1 / (N l:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h.large_real
  have hu := (hk.const_mul 2).add ho
  rw [mul_zero,zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (.of_forall fun _ => by positivity) ?_
  filter_upwards [hj] with l hl
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hl) (by positivity)

theorem Cut.short_residual (h : Cut α 0 N t K)
    (hj : ∀ᶠ l in atTop, J l ≤ 2*K l+1 ∧ J l ≤ t l) :
    Sizes α N (fun l => t l-J l) := by
  refine ⟨h.pos,h.stable,h.large,?_,?_⟩
  · have hr := h.density.sub (h.short_marks (J := J) (hj.mono fun _ hl => hl.1))
    rw [sub_zero] at hr
    refine hr.congr' ?_
    filter_upwards [hj] with l hl
    rw [Nat.cast_sub hl.2,sub_div]
  · filter_upwards [h.valid] with l hl
    omega

theorem Cut.short_choose (h : Cut α 0 N t K)
    (hj : ∀ᶠ l in atTop, J l ≤ 2*K l+1 ∧ J l ≤ t l) :
    Tendsto (fun l => logb 2 ((N l).choose (J l)) / N l) atTop (𝓝 0) := by
  have hu := (binEntropy_continuous.continuousAt.tendsto.comp
    (h.short_marks (J := J) (hj.mono fun _ hl => hl.1))).div_const (log 2)
  rw [binEntropy_zero,zero_div] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [h.valid,hj] with l hv hl
    have hc := Nat.choose_pos (show J l ≤ N l by omega)
    exact div_nonneg (logb_nonneg (by norm_num) (by exact_mod_cast hc)) (by positivity)
  filter_upwards [h.valid,hj,h.large_pos] with l hv hl hn
  change logb 2 ((N l).choose (J l)) / N l ≤ binEntropy ((J l:ℝ) / N l) / log 2
  by_cases hz : J l = 0
  · simp [hz]
  rw [logb,div_right_comm]
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ)<2)).le
  exact (div_le_iff₀ hn).mpr
    ((log_choose_entropy (Nat.pos_of_ne_zero hz) (show J l < N l by omega)).trans_eq
      (mul_comm _ _))

theorem Cut.endpoint (h : Cut α 0 N t K) (φ : Point) (p : P1)
    (hub : ∀ᶠ l in atTop, ∃ j ≤ 2*K l+1, j ≤ t l ∧
      headLog φ (N l) (t l) p (K l) ≤ logb 2 ((K l:ℝ)+1) +
        logb 2 ((N l).choose j) + headLog φ (N l) (t l-j) p 0 ∧
      (p ≠ none ∨ (t l-j)%2 = 0)) :
    Tendsto (fun l => headLog φ (N l) (t l) p (K l) / N l)
      atTop (𝓝 (envelope φ α p 0)) := by
  obtain ⟨J,hJ⟩ := Filter.skolem.mp hub
  have hj : ∀ᶠ l in atTop, J l ≤ 2*K l+1 ∧ J l ≤ t l :=
    hJ.mono fun _ hl => ⟨hl.1,hl.2.1⟩
  have he := (h.short_residual hj).eval_regular φ p (hJ.mono fun _ hl => hl.2.2.2)
  have hu := (h.log_small.add (h.short_choose hj)).add he
  rw [zero_add,zero_add] at hu
  refine tendsto_order.mpr ⟨fun _ => h.lower φ p,fun a ha => ?_⟩
  filter_upwards [hJ,h.index,hu.eventually_lt_const ha] with l hl hk hv
  apply lt_of_le_of_lt _ hv
  rw [← add_div,← add_div]
  refine div_le_div_of_nonneg_right (hl.2.2.1.trans ?_) (by positivity)
  have hk' : (K l:ℝ)+1 ≤ (t l/2:ℕ)+ (1:ℝ) := by exact_mod_cast Nat.add_le_add_right hk 1
  exact add_le_add_left (add_le_add_left
    ((logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr hk') _) _

end SpechtRankExponents.Block
