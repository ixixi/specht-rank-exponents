module

public import SpechtRankExponents.MovingRank
public import SpechtRankExponents.TruncPrefix
public import SpechtRankExponents.VariationalTransfer

/-! The algebraic restriction applies to every rank between the asymptotic
and ordinary ranks. Only the ordinary rank needs conjugation invariance. -/
@[expose] public section
noncomputable section
open Filter Real SpechtRankSeparation InvariantTensorRank.Tensor
open scoped Classical Topology

namespace SpechtRankExponents
open Binary Block
variable {α ε δ : ℝ} {N t : ℕ → ℕ} {u : ℕ → P1} {φ : Point}

theorem FixedEstimate.moving (he : FixedEstimate φ (envelope φ α) N t)
    (h : Sizes α N t) (hp : ∀ p, PointLimit φ α p) (hu : Tendsto u atTop cofinite) :
    Tendsto (fun n => jetLog φ (N n) (t n) (u n) 0 / N n)
      atTop (𝓝 (envelope φ α none 1)) :=
  (profile h.pos h.stable hp).moving_limit
    (V := fun n c => formLog φ (N n) (t n) c / N n) h.half_large hu he

namespace Net
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] {Φ : Ω → Point}

theorem algebraic_transfer_of_fixed (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t)
    (hp : ∀ ψ p, PointLimit (Φ ψ) α p)
    (he : ∀ ψ, FixedEstimate (Φ ψ) (envelope (Φ ψ) α) N t) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t n/2, c i ≠ 0) →
      ∀ r : ℝ, asymptoticRank (harmonicArray (N n) (t n) (t n/2) c) ≤ r →
        r ≤ rank (harmonicArray (N n) (t n) (t n/2) c) →
        |logb 2 r / N n -
          ⨆ ψ, jetAlgCost (envelope (Φ ψ) α) (envelope (Φ ψ) α none 1) (t n/2) c| < ε := by
  have := hd.nonempty
  have hb := h.jetEnvelope_of hp (fun _ => profile_net hc h.pos h.stable)
  have hu := hb.algebraic_uniform (ε := ε/3) (N := N) (t := t) h.half_large
    (fun _ => rank_variational_of_fixed hc hd h hb.profile he)
  have hq : 0 < ε/3 := by positivity
  filter_upwards [hu hq,transfer hc hd h hb.profile he hq] with n h₁ h₂ c hc' r hr hR
  have hi := abs_lt.mp (h₁ c hc')
  have hj := abs_lt.mp (h₂ c hc' r hr hR)
  have hk := abs_lt.mp (h₂ c hc' _ (asymptotic_le_rank _) le_rfl)
  unfold rankRate at hi
  rw [abs_lt]
  constructor <;> linarith

/-- A single set of centres works even at the smallest rank in the interval. -/
theorem algebraic_common_of_fixed (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t)
    (hp : ∀ ψ p, PointLimit (Φ ψ) α p)
    (he : ∀ ψ, FixedEstimate (Φ ψ) (envelope (Φ ψ) α) N t) (hδ : 0 < δ) :
    AlgebraicAllocation N t
      (fun n c => logb 2 (asymptoticRank (harmonicArray (N n) (t n) (t n/2) c)) / N n)
      ((⨆ ψ, envelope (Φ ψ) α none 1) - δ) := by
  have := hd.nonempty
  have hb := h.jetEnvelope_of hp (fun _ => profile_net hc h.pos h.stable)
  have hu := hb.algebraic_common (N := N) (t := t) h.half_large h.valid
    (fun _ => rank_variational_of_fixed hc hd h hb.profile he) (half_pos hδ)
  apply hu.transfer
  filter_upwards [transfer hc hd h hb.profile he (show 0 < δ/4 by positivity)] with n hn c hc'
  have hi := abs_lt.mp (hn c hc' _ (asymptotic_le_rank _) le_rfl)
  have hj := abs_lt.mp (hn c hc' _ le_rfl (asymptotic_le_rank _))
  unfold rankRate
  linarith

theorem moving_rank_of_fixed (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t)
    (hp : ∀ ψ p, PointLimit (Φ ψ) α p)
    (he : ∀ ψ, FixedEstimate (Φ ψ) (envelope (Φ ψ) α) N t) (hu : Tendsto u atTop cofinite) :
    Tendsto (fun n => rankRate (N n) (t n) (jet (t n/2) (u n) 0))
      atTop (𝓝 (⨆ ψ, envelope (Φ ψ) α none 1)) := by
  have := hd.nonempty
  have hb := h.jetEnvelope_of hp (fun _ => profile_net hc h.pos h.stable)
  exact hb.moving_limit (V := fun n => rankRate (N n) (t n)) h.half_large hu
    (fun _ => rank_variational_of_fixed hc hd h hb.profile he)

theorem transcendental_rank_of_fixed (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t)
    (hp : ∀ ψ p, PointLimit (Φ ψ) α p)
    (he : ∀ ψ, FixedEstimate (Φ ψ) (envelope (Φ ψ) α) N t)
    (hu : ∀ᶠ n in atTop, ¬ IsAlgPoint (u n)) :
    Tendsto (fun n => rankRate (N n) (t n) (jet (t n/2) (u n) 0))
      atTop (𝓝 (⨆ ψ, envelope (Φ ψ) α none 1)) := by
  have := hd.nonempty
  have hb := h.jetEnvelope_of hp (fun _ => profile_net hc h.pos h.stable)
  exact hb.transcendental_limit (N := N) (t := t) h.half_large hu
    (fun _ => rank_variational_of_fixed hc hd h hb.profile he)

end Net
end SpechtRankExponents
