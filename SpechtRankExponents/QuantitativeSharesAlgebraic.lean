module

public import SpechtRankExponents.QuantitativeSharesAllocation

/-! Quantitative common allocations with algebraic centres for the three
ranks. The ordinary rank result does not require spectral duality. -/
@[expose] public section
noncomputable section
open Filter Topology Real Finset SpechtRankSeparation InvariantTensorRank.Tensor
open scoped Classical

namespace SpechtRankExponents.Net
open Block Binary
variable {Ω : Type*} {Φ : Ω → Point} {α ε δ : ℝ} {A : ℕ → ℕ → (ℕ → ℂ) → ℝ}

theorem algebraic_of_bound_quantitative [Nonempty Ω] (Φ : Ω → Point)
    (ha : 0 < α) (ha' : α ≤ 1/3)
    (hε : 0 < ε) (he : ε < δ) (hδ : δ ≤ ⨆ x, envelope (Φ x) α none 1)
    (hA : ∃ m : ℕ, ∀ n k : ℕ, m ≤ n → 3*k ≤ n → ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) →
      rankRate n k c ≤ A n k c + ε/4) :
    let g := ⨆ x, envelope (Φ x) α none 1
    FractionalAllocation α IsAlgPoint A (g-δ) ((δ-ε)/g) := by
  let g := ⨆ x, envelope (Φ x) α none 1
  let y := g - δ + ε/2
  obtain ⟨x,hy,hη⟩ := near_top_fraction Φ α hε he hδ
  have hb := jet_profile (Φ x) ha ha'
  have hs := shares (Φ x) ha ha' hy
  obtain ⟨D₀,hD₀⟩ := hb.algebraic_span_test hy hs
  let S := (hb.eligible hy).filter IsAlgPoint
  refine ⟨S,jetShare (envelope (Φ x) α) y,?_,?_,?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,hb.share_bounds hy (mem_filter.mp hp).1⟩
  · intro D
    have hu := (total_length_ratio (Φ x) ha ha' (by linarith) hy D).trans
      (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg D))
    exact le_trans (Nat.cast_le.mpr (sum_le_sum_of_subset (filter_subset _ _))) hu
  obtain ⟨m,hm⟩ := hA
  intro N t h
  filter_upwards [h.half_large.eventually (eventually_ge_atTop D₀),h.half_pos,h.valid,
    h.fixed_variation (Φ x) (ε/4) (by positivity),h.large.eventually (eventually_ge_atTop m)]
    with j hn hD hv hu hn' c hc hw
  apply hD₀ (t j) hn hD c hc _ (N j) hv
  intro σ
  have hl := (abs_lt.mp (hu _ (conjugate_nonzero σ hc))).1
  have hv' := formLog_le_rank (Φ x) hv (conjugate_nonzero σ hc)
  change _ ≤ rankRate (N j) (t j) (σ ∘ c) at hv'
  rw [rankRate_conjugate] at hv'
  linarith only [hl,hv',hm _ _ hn' hv c hc,hw]

theorem algebraic_rank_quantitative [Nonempty Ω] (Φ : Ω → Point)
    (ha : 0 < α) (ha' : α ≤ 1/3)
    (hε : 0 < ε) (he : ε < δ) (hδ : δ ≤ ⨆ x, envelope (Φ x) α none 1) :
    let g := ⨆ x, envelope (Φ x) α none 1
    FractionalAllocation α IsAlgPoint rankRate (g-δ) ((δ-ε)/g) :=
  algebraic_of_bound_quantitative Φ ha ha' hε he hδ
    ⟨0,fun _ _ _ _ _ _ => le_add_of_nonneg_right (by positivity)⟩

theorem algebraic_dominating_quantitative (hd : Duality Φ)
    (ha : 0 < α) (ha' : α ≤ 1/3)
    (hε : 0 < ε) (he : ε < δ) (hδ : δ ≤ ⨆ x, envelope (Φ x) α none 1)
    (r : ℕ → ℕ → (ℕ → ℂ) → ℝ)
    (hr : ∀ n k, 3*k ≤ n → ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) →
      asymptoticRank (harmonicArray n k (k/2) c) ≤ r n k c) :
    let g := ⨆ x, envelope (Φ x) α none 1
    FractionalAllocation α IsAlgPoint
      (fun n k c => logb 2 (r n k c) / n) (g-δ) ((δ-ε)/g) := by
  have := hd.nonempty
  apply algebraic_of_bound_quantitative Φ ha ha' hε he hδ
  obtain ⟨m,hm⟩ := rank_attained hd (show 0 < ε/4 by positivity)
  refine ⟨m,?_⟩
  intro n k hn hv c hc
  obtain ⟨x,hx⟩ := hm _ _ hn hv c hc
  exact hx.trans (add_le_add_left
    (formLog_le_of_asymptotic_le (Φ x) hv hc (hr n k hv c hc)) _)

theorem algebraic_asymptotic_quantitative (hd : Duality Φ)
    (ha : 0 < α) (ha' : α ≤ 1/3)
    (hε : 0 < ε) (he : ε < δ) (hδ : δ ≤ ⨆ x, envelope (Φ x) α none 1) :
    let g := ⨆ x, envelope (Φ x) α none 1
    FractionalAllocation α IsAlgPoint
      (fun n k c => logb 2 (asymptoticRank (harmonicArray n k (k/2) c)) / n)
      (g-δ) ((δ-ε)/g) :=
  algebraic_dominating_quantitative hd ha ha' hε he hδ
    (fun n k c => asymptoticRank (harmonicArray n k (k/2) c)) (fun _ _ _ _ _ => le_rfl)

theorem algebraic_border_quantitative (hd : Duality Φ)
    (ha : 0 < α) (ha' : α ≤ 1/3)
    (hε : 0 < ε) (he : ε < δ) (hδ : δ ≤ ⨆ x, envelope (Φ x) α none 1) :
    let g := ⨆ x, envelope (Φ x) α none 1
    FractionalAllocation α IsAlgPoint
      (fun n k c => logb 2 (borderRank (harmonicArray n k (k/2) c)) / n)
      (g-δ) ((δ-ε)/g) :=
  algebraic_dominating_quantitative hd ha ha' hε he hδ
    (fun n k c => borderRank (harmonicArray n k (k/2) c))
    (fun _ _ _ _ _ => asymptotic_le_border _)

end SpechtRankExponents.Net
