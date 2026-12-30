module

public import SpechtRankExponents.AlgebraicTransfer
public import SpechtRankExponents.CommonCutoff
public import SpechtRankExponents.LimitComplete

/-! Choose the algebraic centres and length rule before the sequence of sizes.
For ordinary rank this uses only one spectral point close to the supremum. -/
@[expose] public section
noncomputable section
open Filter Topology Real Finset SpechtRankSeparation InvariantTensorRank.Tensor
open scoped Classical

namespace SpechtRankExponents
open Block Binary

def AlgebraicAcrossSizes (α : ℝ) (A : ℕ → ℕ → (ℕ → ℂ) → ℝ) (z : ℝ) : Prop :=
  ∃ (S : Finset P1) (l : ℕ → P1 → ℕ) (η : ℝ), (∀ p ∈ S, IsAlgPoint p) ∧ 0 < η ∧
    (∀ D, (↑(∑ p ∈ S, l D p) : ℝ) ≤ (1-η) * D) ∧
    ∀ {N t : ℕ → ℕ}, Sizes α N t → ∀ᶠ j in atTop, ∀ c : ℕ → ℂ,
      (∃ i ≤ t j/2, c i ≠ 0) → A (N j) (t j) c ≤ z →
      T (N j) (t j) (t j/2) c ∈
        Submodule.span ℂ (Set.range (spechtJets (N j) (t j) S (l (t j/2))))

variable {α δ z : ℝ} {N t : ℕ → ℕ} {A : ℕ → ℕ → (ℕ → ℂ) → ℝ}

theorem AlgebraicAcrossSizes.along (h : AlgebraicAcrossSizes α A z) (hs : Sizes α N t) :
    AlgebraicAllocation N t (fun j => A (N j) (t j)) z := by
  obtain ⟨S,l,η,hS,hη,hl,he⟩ := h
  exact ⟨S,l,η,hS,hη,hl,he hs⟩

theorem AlgebraicAcrossSizes.common (h : AlgebraicAcrossSizes α A z) :
    CommonAcrossSizes α A z := by
  obtain ⟨S,l,η,_,hη,hl,he⟩ := h
  exact ⟨S,l,η,hη,hl,he⟩

theorem AlgebraicAcrossSizes.cutoff (h : AlgebraicAcrossSizes α A z)
    (ha : 0 < α) (ha' : α ≤ 1/3) :
    ∃ (S : Finset P1) (l : ℕ → P1 → ℕ) (η : ℝ), (∀ p ∈ S, IsAlgPoint p) ∧ 0 < η ∧
      (∀ D, (↑(∑ p ∈ S, l D p) : ℝ) ≤ (1-η) * D) ∧
      ∃ m : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ n k : ℕ, m ≤ n → 3*k ≤ n →
        |(k:ℝ)/n-α| < ε → ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) → A n k c ≤ z →
          T n k (k/2) c ∈ Submodule.span ℂ (Set.range (spechtJets n k S (l (k/2)))) := by
  obtain ⟨S,l,η,hS,hη,hl,he⟩ := h
  exact ⟨S,l,η,hS,hη,hl,(Net.eventually_sizes_iff ha ha' _).mp (fun _ _ => he)⟩

namespace Net
variable {Ω : Type*} {Φ : Ω → Point}

/-- Ordinary rank needs neither compactness nor spectral duality here. -/
theorem algebraic_rank_across [Nonempty Ω] (Φ : Ω → Point)
    (ha : 0 < α) (ha' : α ≤ 1/3) (hδ : 0 < δ) :
    AlgebraicAcrossSizes α rankRate ((⨆ x, envelope (Φ x) α none 1)-δ) := by
  let g := fun x => envelope (Φ x) α none 1
  let y := (⨆ x, g x)-δ/2
  have ht : y < ⨆ x, g x := sub_lt_self _ (half_pos hδ)
  obtain ⟨_,⟨x,rfl⟩,hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty g) ht
  have hp := point_limit (Φ x) α
  have hb := profile ha ha' hp
  have hs := shares_of_limit ha ha' hp hy
  let S := hb.eligible hy
  obtain ⟨D₀,hD₀⟩ := hb.algebraic_span_test hy hs
  refine ⟨S.filter IsAlgPoint, allowedLength (envelope (Φ x) α) y,
    1-∑ p ∈ S, jetShare (envelope (Φ x) α) y p,
    fun _ h => (mem_filter.mp h).2, sub_pos.mpr hs, ?_, ?_⟩
  · intro D
    rw [sub_sub_cancel,mul_comm]
    refine le_trans ?_ (hb.total_length_le hy D)
    exact Nat.cast_le.mpr (sum_le_sum_of_subset (filter_subset _ _))
  intro N t h
  filter_upwards [h.half_large.eventually (eventually_ge_atTop D₀),h.half_pos,h.valid,
    h.fixed_estimate hp (δ/2) (half_pos hδ)] with j hn hD hv he c hc hz
  apply hD₀ (t j) hn hD c hc _ (N j) hv
  intro σ
  have hl := (abs_lt.mp (he _ (conjugate_nonzero σ hc))).1
  have hu := formLog_le_rank (Φ x) hv (conjugate_nonzero σ hc)
  change _ ≤ rankRate (N j) (t j) (σ ∘ c) at hu
  rw [rankRate_conjugate] at hu
  change rankRate (N j) (t j) c ≤ (⨆ x, g x)-δ at hz
  unfold y
  linarith

/-- The same allocation handles any rank dominating asymptotic rank. -/
theorem algebraic_dominating_across (hd : Duality Φ)
    (ha : 0 < α) (ha' : α ≤ 1/3) (hδ : 0 < δ)
    (r : ℕ → ℕ → (ℕ → ℂ) → ℝ)
    (hr : ∀ n k, 3*k ≤ n → ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) →
      asymptoticRank (harmonicArray n k (k/2) c) ≤ r n k c) :
    AlgebraicAcrossSizes α (fun n k c => logb 2 (r n k c) / n)
      ((⨆ x, envelope (Φ x) α none 1)-δ) := by
  have := hd.nonempty
  obtain ⟨S,l,η,hS,hη,hl,he⟩ := algebraic_rank_across Φ ha ha' (half_pos hδ)
  obtain ⟨m,hm⟩ := rank_attained hd (half_pos hδ)
  refine ⟨S,l,η,hS,hη,hl,?_⟩
  intro N t h
  filter_upwards [he h,h.large.eventually (eventually_ge_atTop m),h.valid]
    with j hw hn hv c hc hz
  obtain ⟨x,hx⟩ := hm _ _ hn hv c hc
  have hu := formLog_le_of_asymptotic_le (Φ x) hv hc (hr _ _ hv c hc)
  apply hw c hc
  unfold rankRate
  linarith

theorem algebraic_asymptotic_across (hd : Duality Φ)
    (ha : 0 < α) (ha' : α ≤ 1/3) (hδ : 0 < δ) :
    AlgebraicAcrossSizes α (fun n k c => logb 2 (asymptoticRank (harmonicArray n k (k/2) c)) / n)
      ((⨆ x, envelope (Φ x) α none 1)-δ) :=
  algebraic_dominating_across hd ha ha' hδ (fun n k c => asymptoticRank (harmonicArray n k (k/2) c))
    (fun _ _ _ _ _ => le_rfl)

theorem algebraic_border_across (hd : Duality Φ)
    (ha : 0 < α) (ha' : α ≤ 1/3) (hδ : 0 < δ) :
    AlgebraicAcrossSizes α (fun n k c => logb 2 (borderRank (harmonicArray n k (k/2) c)) / n)
      ((⨆ x, envelope (Φ x) α none 1)-δ) :=
  algebraic_dominating_across hd ha ha' hδ (fun n k c => borderRank (harmonicArray n k (k/2) c))
    (fun _ _ _ _ _ => asymptotic_le_border _)

end Net
end SpechtRankExponents
