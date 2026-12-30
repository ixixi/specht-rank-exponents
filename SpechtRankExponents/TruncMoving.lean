module

public import SpechtRankExponents.TruncProfile
public import SpechtRankExponents.Variational

/-! The three estimates at the same size. The truncation index may
vary without a limiting density. -/
@[expose] public section
noncomputable section
open Finset Filter Real SpechtRankSeparation InvariantTensorRank.Tensor
open scoped Classical

namespace SpechtRankExponents.Block
open Binary
variable {α ε : ℝ} {N t : ℕ → ℕ}
  {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] {Φ : Ω → Point}

/-- The coordinate maximum and the supremum over the entire nonzero
prefix have the same moving target. Every admissible rising factorial
ratio realizes the coordinate maximum up to a uniform error. -/
theorem Sizes.moving_rank (h : Sizes α N t) (hc : Net.Pointwise Φ) (hd : Net.Duality Φ)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ J ≤ t n/2,
      let s := ((min (J+1) (t n/2) : ℕ) : ℝ) / (t n/2 : ℕ)
      let γ := ⨆ x, envelope (Φ x) α (some 0) s
      let m := logb 2 ((range (J+1)).sup (fun i => rankOnBasis (F (N n) (t n) i)) : ℕ) / N n
      |m - γ| < ε ∧ |sSup (spanRankLogs (N n) (t n) J) - γ| < ε ∧
      ∀ L u v : ℂ, L * rising u (J+1) * rising v J * rising (v-u) J ≠ 0 →
        |logb 2 (rank (harmonicArray (N n) (t n) (t n/2) (risingSeq L u v J))) / N n - m| < ε := by
  have := hd.nonempty
  have H := h.truncation_rank hc hd
  filter_upwards [h.valid,h.half_pos,Net.rank_variational hc hd h (_root_.half_pos hε),
    H.uniform_rank hε] with n hN hD hv hr J hJ
  have he : VariationalError (fun x => envelope (Φ x) α) (t n/2)
      (fun c => logb 2 (rank (harmonicArray (N n) (t n) (t n/2) c)) / N n) (ε/2) := hv
  obtain ⟨h₁,h₂⟩ := H.profiles.prefix_values_error hD hJ he
  rw [log_rankPrefix, rankPrefix_eq _ hJ] at h₁
  have h₃ := hr J hJ
  rw [rankPrefix_eq _ hJ] at h₃
  dsimp only
  rw [spanRankLogs_eq hN hJ]
  exact ⟨h₁.trans_lt (half_lt_self hε),h₂.trans_lt (half_lt_self hε),h₃⟩

/-- The corresponding estimates for a single fixed point. -/
theorem Sizes.moving_price (h : Sizes α N t) (φ : Point) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ J ≤ t n/2,
      let s := ((min (J+1) (t n/2) : ℕ) : ℝ) / (t n/2 : ℕ)
      let γ := envelope φ α (some 0) s
      let m := headLog φ (N n) (t n) (some 0) J / N n
      let W := {w | w ∈ initialSpan (F (N n) (t n)) J ∧ w ≠ 0}
      |m - γ| < ε ∧
      |sSup ((fun w => logb 2 (φ.price (N n) (t n) w) / N n) '' W) - γ| < ε ∧
      ∀ L u v : ℂ, L * rising u (J+1) * rising v J * rising (v-u) J ≠ 0 →
        |formLog φ (N n) (t n) (risingSeq L u v J) / N n - m| < ε := by
  have H := h.truncation_price φ
  filter_upwards [h.valid,h.half_pos,h.fixed_estimate (point_limit φ α) _ (_root_.half_pos hε),
    H.uniform_price h.valid hε] with n hN hD hv hr J hJ
  have he : VariationalError (fun _ : Unit => envelope φ α) (t n/2)
      (fun c => formLog φ (N n) (t n) c / N n) (ε/2) := by
    intro c hc
    simpa only [ciSup_unique] using hv c hc
  obtain ⟨h₁,h₂⟩ := H.profiles.prefix_values_error hD hJ he
  simp only [prefixGamma,ciSup_unique,head_prefix φ hN hJ] at h₁ h₂
  dsimp only
  rw [← prefixValues_image hN hJ]
  exact ⟨h₁.trans_lt (half_lt_self hε),h₂.trans_lt (half_lt_self hε),hr J hJ⟩

end SpechtRankExponents.Block
