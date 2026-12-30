module

public import SpechtRankExponents.TruncHarmonic
public import SpechtRankExponents.FixedLimit
public import SpechtRankExponents.LimitComplete

/-! The truncation laws for actual sizes and spectral evaluations. -/
@[expose] public section
noncomputable section
open Finset Filter Real SpechtRankSeparation InvariantTensorRank.Tensor
open scoped Classical Topology

namespace SpechtRankExponents.Block
open Binary
variable {α s : ℝ} {N t j : ℕ → ℕ} {J D : ℕ}
  {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] {Φ : Ω → Point}


theorem Sizes.jetEnvelope (h : Sizes α N t) (hc : Net.Pointwise Φ) :
    JetEnvelope (fun x => envelope (Φ x) α) (fun x => envelope (Φ x) α none 1) :=
  h.jetEnvelope_of (fun x => point_limit (Φ x) α) (fun _ => Net.profile_net hc h.pos h.stable)

/-- The finite cost equality does not require the spectral duality theorem. -/
theorem cost_prefix_exact (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hD : 0 < D) (hj : J ≤ D) :
    prefixMax (jetCost (envelope φ α) D) J =
      envelope φ α (some 0) ((min (J+1) D : ℕ) / (D : ℝ)) := by
  obtain ⟨_,_,h,_⟩ := canonical_sizes ha ha'
  exact (profile ha ha' (point_limit φ α)).prefix_exact ((h.singleton (point_limit φ α)).shares ()) hD hj

theorem joint_cost_prefix_exact [Nonempty Ω] (hc : Net.Pointwise Φ)
    (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) (hj : J ≤ D) :
    prefixMax (fun c => ⨆ x, jetCost (envelope (Φ x) α) D c) J =
      ⨆ x, envelope (Φ x) α (some 0) ((min (J+1) D : ℕ) / (D : ℝ)) := by
  obtain ⟨_,_,h,_⟩ := canonical_sizes ha ha'
  exact (h.jetEnvelope hc).sup_prefix_exact hD hj

theorem Sizes.truncation_price (h : Sizes α N t) (φ : Point) :
    TruncationLaw (fun _ : Unit => envelope φ α) (fun _ => envelope φ α none 1)
      (half t) (fun n c => formLog φ (N n) (t n) c / N n) :=
  h.truncation_price_of (point_limit φ α) (h.fixed_estimate (point_limit φ α))

theorem Sizes.truncation_rank (h : Sizes α N t) (hc : Net.Pointwise Φ) (hd : Net.Duality Φ) :
    TruncationLaw (fun x => envelope (Φ x) α) (fun x => envelope (Φ x) α none 1)
      (half t) (fun n c => logb 2 (rank (harmonicArray (N n) (t n) (t n/2) c)) / N n) :=
  h.truncation_rank_of hc hd (fun x => point_limit (Φ x) α) (fun x => h.fixed_estimate (point_limit (Φ x) α))

/-- The truncation index and the three complex parameters may all vary.
The boundary value s=1 does not require eventual full length. -/
theorem Cut.rising_price (h : Cut α s N t j) (φ : Point) {L u v : ℕ → ℂ}
    (ha : ∀ᶠ n in atTop,
      L n * rising (u n) (j n+1) * rising (v n) (j n) * rising (v n-u n) (j n) ≠ 0) :
    Tendsto (fun n => formLog φ (N n) (t n) (risingSeq (L n) (u n) (v n) (j n)) / N n)
      atTop (𝓝 (envelope φ α (some 0) s)) := by
  have hl := (h.toSizes.truncation_price φ).rising_limit h.index h.order ha
  simpa only [prefixGamma,ciSup_unique] using hl

theorem Cut.rising_rank (h : Cut α s N t j) (hc : Net.Pointwise Φ) (hd : Net.Duality Φ)
    {L u v : ℕ → ℂ}
    (ha : ∀ᶠ n in atTop,
      L n * rising (u n) (j n+1) * rising (v n) (j n) * rising (v n-u n) (j n) ≠ 0) :
    Tendsto (fun n => logb 2 (rank (harmonicArray (N n) (t n) (t n/2)
      (risingSeq (L n) (u n) (v n) (j n)))) / N n)
      atTop (𝓝 (⨆ x, envelope (Φ x) α (some 0) s)) :=
  (h.toSizes.truncation_rank hc hd).rising_limit h.index h.order ha

end SpechtRankExponents.Block
