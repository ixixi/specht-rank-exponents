module

public import SpechtRankExponents.AlgebraicAcross

/-! Variational formula restricted to algebraic centres after the supremum,
and extremal exponents at evaluation points. -/
@[expose] public section
noncomputable section
open Filter Real SpechtRankSeparation InvariantTensorRank.Tensor
open scoped Classical Topology

namespace SpechtRankExponents
open Binary Block
variable {α ε : ℝ} {N t : ℕ → ℕ} {u : ℕ → P1} {p : P1}

theorem Block.Sizes.moving_point (h : Sizes α N t) (φ : Point) (hu : Tendsto u atTop cofinite) :
    Tendsto (fun n => jetLog φ (N n) (t n) (u n) 0 / N n)
      atTop (𝓝 (envelope φ α none 1)) :=
  (h.fixed_estimate (point_limit φ α)).moving h (point_limit φ α) hu

namespace Net
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] {Φ : Ω → Point}

theorem algebraic_transfer (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t n/2, c i ≠ 0) →
      ∀ r : ℝ, asymptoticRank (harmonicArray (N n) (t n) (t n/2) c) ≤ r →
        r ≤ rank (harmonicArray (N n) (t n) (t n/2) c) →
        |logb 2 r / N n -
          ⨆ ψ, jetAlgCost (envelope (Φ ψ) α) (envelope (Φ ψ) α none 1) (t n/2) c| < ε :=
  algebraic_transfer_of_fixed hc hd h (fun ψ => point_limit (Φ ψ) α)
    (fun ψ => h.fixed_estimate (point_limit (Φ ψ) α)) hε

theorem algebraic_near (hc : Pointwise Φ) (hd : Duality Φ)
    (ha : 0 < α) (ha' : α ≤ 1/3) (hε : 0 < ε) :
    ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n k : ℕ, m ≤ n → 3*k ≤ n →
      |(k:ℝ) / n - α| < δ → ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) →
      ∀ r : ℝ, asymptoticRank (harmonicArray n k (k/2) c) ≤ r →
        r ≤ rank (harmonicArray n k (k/2) c) →
        |logb 2 r / n -
          ⨆ ψ, jetAlgCost (envelope (Φ ψ) α) (envelope (Φ ψ) α none 1) (k/2) c| < ε := by
  apply (eventually_sizes_iff ha ha' _).mp
  exact fun _ _ h => algebraic_transfer hc hd h hε

theorem algebraic_rank (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t n/2, c i ≠ 0) →
      |logb 2 (rank (harmonicArray (N n) (t n) (t n/2) c)) / N n -
        ⨆ ψ, jetAlgCost (envelope (Φ ψ) α) (envelope (Φ ψ) α none 1) (t n/2) c| < ε := by
  filter_upwards [algebraic_transfer hc hd h hε] with n hn c hne
  exact hn c hne _ (asymptotic_le_rank _) le_rfl

theorem algebraic_border (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t n/2, c i ≠ 0) →
      |logb 2 (borderRank (harmonicArray (N n) (t n) (t n/2) c)) / N n -
        ⨆ ψ, jetAlgCost (envelope (Φ ψ) α) (envelope (Φ ψ) α none 1) (t n/2) c| < ε := by
  filter_upwards [algebraic_transfer hc hd h hε] with n hn c hne
  exact hn c hne _ (asymptotic_le_border _) (by exact_mod_cast border_le_rank _)

theorem algebraic_asymptotic (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t n/2, c i ≠ 0) →
      |logb 2 (asymptoticRank (harmonicArray (N n) (t n) (t n/2) c)) / N n -
        ⨆ ψ, jetAlgCost (envelope (Φ ψ) α) (envelope (Φ ψ) α none 1) (t n/2) c| < ε := by
  filter_upwards [algebraic_transfer hc hd h hε] with n hn c hne
  exact hn c hne _ le_rfl (asymptotic_le_rank _)

theorem moving_rank (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t)
    (hu : Tendsto u atTop cofinite) :
    Tendsto (fun n => rankRate (N n) (t n) (jet (t n/2) (u n) 0))
      atTop (𝓝 (⨆ ψ, envelope (Φ ψ) α none 1)) :=
  moving_rank_of_fixed hc hd h (fun ψ => point_limit (Φ ψ) α)
    (fun ψ => h.fixed_estimate (point_limit (Φ ψ) α)) hu

theorem transcendental_rank (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t)
    (hu : ∀ᶠ n in atTop, ¬ IsAlgPoint (u n)) :
    Tendsto (fun n => rankRate (N n) (t n) (jet (t n/2) (u n) 0))
      atTop (𝓝 (⨆ ψ, envelope (Φ ψ) α none 1)) :=
  transcendental_rank_of_fixed hc hd h (fun ψ => point_limit (Φ ψ) α)
    (fun ψ => h.fixed_estimate (point_limit (Φ ψ) α)) hu

theorem fixed_transcendental_rank (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t)
    (hp : ¬ IsAlgPoint p) :
    Tendsto (fun n => rankRate (N n) (t n) (jet (t n/2) p 0))
      atTop (𝓝 (⨆ ψ, envelope (Φ ψ) α none 1)) :=
  transcendental_rank (u := fun _ => p) hc hd h (.of_forall fun _ => hp)

end Net

/-- A nonempty restricted family also attains its infimum. -/
theorem JetProfile.algebraic_cost_attained {b : P1 → ℝ → ℝ} {g : ℝ}
    {D : ℕ} {c : ℕ → ℂ} (hb : JetProfile b g) (hn : (jetAlgCosts b D c).Nonempty) :
    IsLeast (jetAlgCosts b D c) (jetAlgCost b g D c) := by
  rw [jetAlgCost_nonempty hb hn]
  suffices ∃ x, IsLeast (jetAlgCosts b D c) x by
    obtain ⟨x,hx⟩ := this
    rwa [hx.csInf_eq]
  by_cases h : ∃ x ∈ jetAlgCosts b D c, x < g
  · obtain ⟨x,hx,hg⟩ := h
    let s := jetAlgCosts b D c ∩ Set.Iic x
    have hne : s.Nonempty := ⟨x,hx,le_rfl⟩
    have hf : s.Finite := (hb.finite_costs D c hg).subset
      (fun _ hy => ⟨jetAlgCosts_subset hy.1,hy.2⟩)
    have hi := hne.csInf_mem hf
    refine ⟨sInf s,hi.1,?_⟩
    intro v hv
    rcases le_total v x with h|h
    · exact csInf_le hf.bddBelow ⟨hv,h⟩
    · exact le_trans hi.2 h
  · obtain ⟨x,hx⟩ := hn
    exact ⟨x,hx,fun v hv =>
      (hb.cost_le_top (jetAlgCosts_subset hx)).trans (not_lt.mp fun hl => h ⟨v,hv,hl⟩)⟩

end SpechtRankExponents
