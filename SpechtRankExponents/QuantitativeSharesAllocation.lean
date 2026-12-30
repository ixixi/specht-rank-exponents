module

public import SpechtRankExponents.QuantitativeShares
public import SpechtRankExponents.AlgebraicAcross

/-! Length savings with prescribed slack, including the algebraic restriction
for rank. The choice of a near-maximizer needs no attainment theorem. -/
@[expose] public section
noncomputable section
open Filter Topology Real Finset SpechtRankSeparation InvariantTensorRank.Tensor
open scoped Classical

namespace SpechtRankExponents
open Block Binary

/-- The centres satisfy the predicate C. One fixed fraction per centre gives
the whole length rule, chosen before the sequence of sizes and the input. -/
def FractionalAllocation (α : ℝ) (C : P1 → Prop)
    (A : ℕ → ℕ → (ℕ → ℂ) → ℝ) (z η : ℝ) : Prop :=
  ∃ (S : Finset P1) (s : P1 → ℝ), (∀ p ∈ S, C p ∧ 0 ≤ s p ∧ s p < 1) ∧
    (∀ D : ℕ, (↑(∑ p ∈ S, ⌊D * s p⌋₊) : ℝ) ≤ (1-η) * D) ∧
    ∀ {N t : ℕ → ℕ}, Sizes α N t → ∀ᶠ j in atTop, ∀ c : ℕ → ℂ,
      (∃ i ≤ t j/2, c i ≠ 0) → A (N j) (t j) c ≤ z →
      T (N j) (t j) (t j/2) c ∈
        Submodule.span ℂ (Set.range
          (spechtJets (N j) (t j) S (fun p => ⌊(↑(t j/2) : ℝ) * s p⌋₊)))

variable {α ε δ η z y : ℝ} {C : P1 → Prop} {A : ℕ → ℕ → (ℕ → ℂ) → ℝ}

theorem FractionalAllocation.cutoff (h : FractionalAllocation α C A z η)
    (ha : 0 < α) (ha' : α ≤ 1/3) :
    ∃ (S : Finset P1) (s : P1 → ℝ), (∀ p ∈ S, C p ∧ 0 ≤ s p ∧ s p < 1) ∧
      (∀ D : ℕ, (↑(∑ p ∈ S, ⌊D * s p⌋₊) : ℝ) ≤ (1-η) * D) ∧
      ∃ m : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ n k : ℕ, m ≤ n → 3*k ≤ n →
        |(k:ℝ)/n-α| < ρ → ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) → A n k c ≤ z →
          T n k (k/2) c ∈ Submodule.span ℂ
            (Set.range (spechtJets n k S (fun p => ⌊(↑(k/2) : ℝ) * s p⌋₊))) := by
  obtain ⟨S,s,hS,hl,he⟩ := h
  exact ⟨S,s,hS,hl,(Net.eventually_sizes_iff ha ha' _).mp (fun _ _ => he)⟩

theorem Block.fractional_of_bound (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hy₀ : 0 ≤ y) (hy : y < envelope φ α none 1) (hz : z < y)
    (hη : y / envelope φ α none 1 ≤ 1-η)
    (hA : ∀ n k, 3*k ≤ n → ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) →
      formLog φ n k c / n ≤ A n k c) :
    FractionalAllocation α (fun _ => True) A z η := by
  have hb := jet_profile φ ha ha'
  refine ⟨hb.eligible hy,jetShare (envelope φ α) y,
    fun _ hp => ⟨trivial,hb.share_bounds hy hp⟩,fun D =>
      (total_length_ratio φ ha ha' hy₀ hy D).trans
        (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg D)),?_⟩
  intro N t hs
  filter_upwards [hs.valid,hs.half_pos,hs.fixed_variation φ (y-z) (sub_pos.mpr hz)]
    with j hv hD he c hc hw
  apply hb.threshold_span hy (shares φ ha ha' hy) hD hc hv
  linarith only [(abs_lt.mp (he c hc)).1,hA _ _ hv c hc,hw]

theorem Block.common_quantitative (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hε : 0 < ε) (he : ε < δ) (hδ : δ ≤ envelope φ α none 1) :
    FractionalAllocation α (fun _ => True) (fun n k c => formLog φ n k c / n)
      (envelope φ α none 1 - δ) ((δ-ε) / envelope φ α none 1) := by
  have hg := (hε.trans he).trans_le hδ
  apply fractional_of_bound (y := envelope φ α none 1 - (δ-ε)) φ ha ha'
    (by linarith) (by linarith) (by linarith) _ (fun _ _ _ _ _ => le_rfl)
  rw [sub_div,div_self hg.ne']

namespace Net
variable {Ω : Type*} {Φ : Ω → Point}

/-- Choose the point before the size sequence, leaving half the slack
for the approximation by finite-size prices. -/
theorem near_top_fraction [Nonempty Ω] (Φ : Ω → Point) (α : ℝ)
    (hε : 0 < ε) (he : ε < δ) (hδ : δ ≤ ⨆ x, envelope (Φ x) α none 1) :
    let g := ⨆ x, envelope (Φ x) α none 1
    let y := g - δ + ε/2
    ∃ x, y < envelope (Φ x) α none 1 ∧
      y / envelope (Φ x) α none 1 ≤ 1 - (δ-ε)/g := by
  let v := fun x => envelope (Φ x) α none 1
  let g := ⨆ x, v x
  have hg : 0 < g := (hε.trans he).trans_le hδ
  have ht : g - ε/2 < g := sub_lt_self _ (half_pos hε)
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := exists_lt_of_lt_csSup (Set.range_nonempty v) ht
  have hv : v x ≤ g := le_ciSup (f := v) ⟨1,by
    rintro _ ⟨u,rfl⟩
    exact (envelope_bounds _ _ _ _).2⟩ x
  have hy : g - δ + ε/2 < v x := by linarith
  have hp : 0 < v x := by linarith
  refine ⟨x,hy,(div_le_iff₀ hp).mpr ?_⟩
  change g - δ + ε/2 ≤ (1 - (δ-ε)/g) * v x
  have hm := mul_le_mul_of_nonneg_left hv (div_nonneg (sub_nonneg.mpr he.le) hg.le)
  rw [div_mul_cancel₀ _ hg.ne'] at hm
  linarith

theorem common_dominating_quantitative [Nonempty Ω] (Φ : Ω → Point)
    (ha : 0 < α) (ha' : α ≤ 1/3)
    (hε : 0 < ε) (he : ε < δ) (hδ : δ ≤ ⨆ x, envelope (Φ x) α none 1)
    (r : ℕ → ℕ → (ℕ → ℂ) → ℝ)
    (hr : ∀ n k, 3*k ≤ n → ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) →
      asymptoticRank (harmonicArray n k (k/2) c) ≤ r n k c) :
    let g := ⨆ x, envelope (Φ x) α none 1
    FractionalAllocation α (fun _ => True)
      (fun n k c => logb 2 (r n k c) / n) (g-δ) ((δ-ε)/g) := by
  obtain ⟨x,hy,hη⟩ := near_top_fraction Φ α hε he hδ
  exact fractional_of_bound (Φ x) ha ha' (by linarith) hy (by linarith) hη
    (fun n k hv c hc => formLog_le_of_asymptotic_le (Φ x) hv hc (hr n k hv c hc))

end Net
end SpechtRankExponents
