module

public import SpechtRankExponents.TruncSpan
public import SpechtRankExponents.RisingAsymptotic
public import SpechtRankExponents.VariationalTransfer

/-! A single threshold for all prefixes. We give the coordinate
maxima in terms of the harmonic arrays and the actual Taylor prices. -/
@[expose] public section
noncomputable section
open Finset Filter Real SpechtRankSeparation InvariantTensorRank.Tensor
open scoped Classical Topology

namespace SpechtRankExponents
open Block Binary

variable {Ω : Type*} {Φ : Ω → Point} {α s ε : ℝ} {N t j : ℕ → ℕ} {φ : Point}

theorem Block.Sizes.truncation_price_of (h : Sizes α N t) (hp : ∀ p, PointLimit φ α p)
    (he : FixedEstimate φ (envelope φ α) N t) :
    TruncationLaw (fun _ : Unit => envelope φ α) (fun _ => envelope φ α none 1)
      (half t) (fun n c => formLog φ (N n) (t n) c / N n) := by
  apply (h.singleton hp).truncation h.half_large
  intro δ hδ
  filter_upwards [he δ hδ] with n hE c hc
  simpa only [ciSup_unique,half] using hE c hc

theorem Block.Sizes.truncation_rank_of [TopologicalSpace Ω] [CompactSpace Ω]
    (h : Sizes α N t) (hc : Net.Pointwise Φ) (hd : Net.Duality Φ)
    (hp : ∀ x p, PointLimit (Φ x) α p)
    (he : ∀ x, FixedEstimate (Φ x) (envelope (Φ x) α) N t) :
    TruncationLaw (fun x => envelope (Φ x) α) (fun x => envelope (Φ x) α none 1)
      (half t) (fun n c => logb 2 (rank (harmonicArray (N n) (t n) (t n/2) c)) / N n) := by
  have := hd.nonempty
  have hb := h.jetEnvelope_of hp (fun _ => Net.profile_net hc h.pos h.stable)
  exact hb.truncation h.half_large (fun _ => Net.rank_variational_of_fixed hc hd h hb.profile he)

variable {b : Ω → P1 → ℝ → ℝ} {g : Ω → ℝ}

/-- The log of the finite maximum of the coordinate ranks has the
same limit as the supremum over their span. -/
theorem TruncationLaw.prefix_rank_limit
    (h : TruncationLaw b g (half t)
      (fun n c => logb 2 (rank (harmonicArray (N n) (t n) (t n/2) c)) / N n))
    (hj : ∀ᶠ n in atTop, j n ≤ t n/2) (hs : Tendsto (frac t j) atTop (𝓝 s)) :
    Tendsto (fun n => logb 2 (rankPrefix (N n) (t n) (j n)) / N n)
      atTop (𝓝 (prefixGamma b s)) := by
  simpa only [log_rankPrefix] using (h.prefix_limits (j := j) hj hs).1

theorem TruncationLaw.uniform_rank
    (h : TruncationLaw b g (half t)
      (fun n c => logb 2 (rank (harmonicArray (N n) (t n) (t n/2) c)) / N n))
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ J ≤ t n/2, ∀ L u v : ℂ,
      L * rising u (J+1) * rising v J * rising (v-u) J ≠ 0 →
      |logb 2 (rank (harmonicArray (N n) (t n) (t n/2) (risingSeq L u v J))) / N n -
        logb 2 (rankPrefix (N n) (t n) J) / N n| < ε := by
  simpa only [log_rankPrefix,half] using h.uniform ε hε

theorem TruncationLaw.uniform_price
    (h : TruncationLaw b g (half t) (fun n c => formLog φ (N n) (t n) c / N n))
    (hst : ∀ᶠ n in atTop, 3*t n ≤ N n) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ J ≤ t n/2, ∀ L u v : ℂ,
      L * rising u (J+1) * rising v J * rising (v-u) J ≠ 0 →
      |formLog φ (N n) (t n) (risingSeq L u v J) / N n -
        headLog φ (N n) (t n) (some 0) J / N n| < ε := by
  filter_upwards [h.uniform ε hε,hst] with n hn hN J hJ L u v ha
  rw [← head_prefix φ hN hJ]
  exact hn J hJ L u v ha

end SpechtRankExponents
