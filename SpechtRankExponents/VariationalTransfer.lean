module

public import SpechtRankExponents.VariationalDual
public import SpechtRankExponents.Common

/-! Uniform transfer from the fixed-point estimate to all ranks between the
asymptotic and ordinary ranks. The infimum in each cost stays inside the supremum. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation InvariantTensorRank.Tensor Filter Topology Real
namespace SpechtRankExponents.Net
open Binary Block

variable {Ω : Type*} {Φ : Ω → Point} {α ε : ℝ} {N t : ℕ → ℕ}

theorem cost_bdd (Φ : Ω → Point)
    (hp : ∀ x, JetProfile (envelope (Φ x) α) (envelope (Φ x) α none 1))
    {D : ℕ} (hD : 0 < D) (c : ℕ → ℂ) :
    BddAbove (Set.range (fun x => jetCost (envelope (Φ x) α) D c)) := by
  refine ⟨1,?_⟩
  rintro _ ⟨x,rfl⟩
  exact (jetCost_le_top (hp x) hD c).trans (envelope_bounds _ _ _ _).2

/-- For a given tolerance, one size cutoff covers all coefficient vectors
and every intermediate rank. -/
theorem transfer [TopologicalSpace Ω] [CompactSpace Ω]
    (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t)
    (hp : ∀ x, JetProfile (envelope (Φ x) α) (envelope (Φ x) α none 1))
    (he : ∀ x, FixedEstimate (Φ x) (envelope (Φ x) α) N t) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      ∀ r : ℝ, asymptoticRank (harmonicArray (N l) (t l) (t l/2) c) ≤ r →
        r ≤ rank (harmonicArray (N l) (t l) (t l/2) c) →
        |logb 2 r / N l - ⨆ x : Ω, jetCost (envelope (Φ x) α) (t l/2) c| < ε := by
  have := hd.nonempty
  let δ := ε / 4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨S,m,hs⟩ := one_sided hc (Fin 2) hδ
  obtain ⟨j,hj⟩ := rank_attained hd hδ
  have hs' : ∀ᶠ l in atTop, ∀ x ∈ S, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      |formLog (Φ x) (N l) (t l) c / N l -
        jetCost (envelope (Φ x) α) (t l/2) c| < δ :=
    (eventually_all_finset S).mpr (fun x _ => he x δ hδ)
  filter_upwards [hs',h.large.eventually (eventually_ge_atTop m),
    h.large.eventually (eventually_ge_atTop j),h.valid,h.half_pos] with l hl hm hJ hv hD c hne r hr hR
  rw [abs_lt]
  constructor
  · have hu : (⨆ x : Ω, jetCost (envelope (Φ x) α) (t l/2) c) ≤
        logb 2 r / N l + 2 * δ := by
      refine ciSup_le fun y => ?_
      obtain ⟨x,hx,hxy⟩ := hs y
      have hcost := cost_compare (hp y) (hp x) hD
        (Dominates.profile hxy h.pos h.stable) c
      have hform := formLog_le_of_asymptotic_le (Φ x) hv hne hr
      linarith [(abs_lt.mp (hl x hx c hne)).1]
    unfold δ at hu
    linarith
  · obtain ⟨y,hy⟩ := hj _ _ hJ hv c hne
    obtain ⟨x,hx,hxy⟩ := hs y
    have hform := Dominates.price hxy (c := c) (t := t l) hm (form_one_le (Φ y) hv hne)
    have hsup := le_ciSup (cost_bdd Φ hp hD c) x
    have hr' := (zero_lt_one.trans_le (form_one_le (Φ x) hv hne)).trans_le
      ((value_le_asymptotic (Φ x) (harmonicArray (N l) (t l) (t l/2) c)).trans hr)
    have hu := div_le_div_of_nonneg_right
      ((logb_le_logb (by norm_num : (1:ℝ) < 2) hr' (hr'.trans_le hR)).mpr hR)
      (Nat.cast_nonneg (N l) : 0 ≤ (N l:ℝ))
    have hgap := (abs_lt.mp (hl x hx c hne)).2
    unfold δ at hy hform hgap
    linarith

variable [TopologicalSpace Ω] [CompactSpace Ω]

theorem rank_variational_of_fixed (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t)
    (hp : ∀ x, JetProfile (envelope (Φ x) α) (envelope (Φ x) α none 1))
    (he : ∀ x, FixedEstimate (Φ x) (envelope (Φ x) α) N t) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      |logb 2 (rank (harmonicArray (N l) (t l) (t l/2) c)) / N l -
        ⨆ x : Ω, jetCost (envelope (Φ x) α) (t l/2) c| < ε := by
  filter_upwards [transfer hc hd h hp he hε] with l hl c hne
  exact hl c hne _ (asymptotic_le_rank _) le_rfl

theorem border_variational_of_fixed (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t)
    (hp : ∀ x, JetProfile (envelope (Φ x) α) (envelope (Φ x) α none 1))
    (he : ∀ x, FixedEstimate (Φ x) (envelope (Φ x) α) N t) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      |logb 2 (borderRank (harmonicArray (N l) (t l) (t l/2) c)) / N l -
        ⨆ x : Ω, jetCost (envelope (Φ x) α) (t l/2) c| < ε := by
  filter_upwards [transfer hc hd h hp he hε] with l hl c hne
  exact hl c hne _ (asymptotic_le_border _) (by exact_mod_cast border_le_rank _)

theorem asymptotic_variational_of_fixed (hc : Pointwise Φ) (hd : Duality Φ)
    (h : Sizes α N t)
    (hp : ∀ x, JetProfile (envelope (Φ x) α) (envelope (Φ x) α none 1))
    (he : ∀ x, FixedEstimate (Φ x) (envelope (Φ x) α) N t) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      |logb 2 (asymptoticRank (harmonicArray (N l) (t l) (t l/2) c)) / N l -
        ⨆ x : Ω, jetCost (envelope (Φ x) α) (t l/2) c| < ε := by
  filter_upwards [transfer hc hd h hp he hε] with l hl c hne
  exact hl c hne _ le_rfl (asymptotic_le_rank _)

end SpechtRankExponents.Net
