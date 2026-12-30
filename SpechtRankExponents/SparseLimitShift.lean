module

public import SpechtRankExponents.EndpointLimit
public import SpechtRankExponents.SparseCostDefs

/-! Uniform estimates on the shifted and unshifted endpoint grids. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Filter Topology Real

namespace SpechtRankExponents
variable {D i : ℕ} {c : ℕ → ℂ} {ε α : ℝ}

theorem occupiedMax_realized (hc : ∃ i ≤ D, c i ≠ 0) (v : ℕ → ℝ) :
    ∃ i ∈ coeffSupport D c, occupiedMax D c v = v i := by
  obtain ⟨i,hi,h⟩ := (coeffSupport D c).exists_max_image v (coeffSupport_nonempty.mpr hc)
  exact ⟨i,hi,le_antisymm ((occupiedMax_le_iff hc).mpr h) (le_occupiedMax v hi)⟩

theorem occupiedMax_error (hc : ∃ i ≤ D, c i ≠ 0) {v u : ℕ → ℝ}
    (h : ∀ i ∈ coeffSupport D c, |v i - u i| < ε) :
    |occupiedMax D c v - occupiedMax D c u| < ε := by
  rw [abs_lt]
  constructor
  · obtain ⟨i,hi,he⟩ := occupiedMax_realized hc u
    linarith [(abs_lt.mp (h i hi)).1, le_occupiedMax v hi]
  · obtain ⟨i,hi,he⟩ := occupiedMax_realized hc v
    linarith [(abs_lt.mp (h i hi)).2, le_occupiedMax u hi]

theorem shiftedOrder_error (hi : i ≤ D) :
    |shiftedOrder D i - (i:ℝ)/D| ≤ 1/(D:ℝ) := by
  have hu : (i:ℝ)/D ≤ shiftedOrder D i :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_min (by omega) hi)) (Nat.cast_nonneg _)
  rw [abs_of_nonneg (sub_nonneg.mpr hu),sub_le_iff_le_add,add_comm,← add_div,← Nat.cast_succ]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (Nat.cast_nonneg _)

theorem Block.endpointPrice_uniform (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ i ≤ D,
      |endpointPrice (envelope φ α) D i - endpointProfile φ α ((i:ℝ)/D)| < ε := by
  obtain ⟨δ,hδ,h⟩ := (jet_profile φ ha ha').uniform he
  filter_upwards [eventually_gt_atTop 0,
    tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hδ] with D hD hδD i hi
  have hu (p : P1) {j : ℕ} (hj : j ≤ D) :=
    h p _ (shiftedOrder_mem hD j) _ (nat_div_mem_unit hD hj)
      ((shiftedOrder_error hj).trans_lt hδD)
  have hc : 1 - (i:ℝ)/D = ((D-i:ℕ):ℝ)/D := by
    rw [Nat.cast_sub hi,sub_div,div_self (by positivity : (D:ℝ) ≠ 0)]
  unfold endpointPrice endpointProfile
  rw [hc]
  exact endpoint_min_error (hu _ hi) (hu _ (Nat.sub_le _ _))

end SpechtRankExponents
