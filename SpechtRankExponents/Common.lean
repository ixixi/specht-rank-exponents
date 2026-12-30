module

public import SpechtRankExponents.ThresholdSum

/-! A single, input-independent allocation for every input exhibiting a fixed loss. -/
@[expose] public section
noncomputable section
open Finset Filter Topology Real SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents

def FixedEstimate (φ : Point) (b : P1 → ℝ → ℝ) (N t : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t n / 2, c i ≠ 0) →
    |formLog φ (N n) (t n) c / N n - jetCost b (t n / 2) c| < ε

/-- Centres, lengths and fractional saving are chosen before the input.
The length rule uses only the integer degree, even on a sequence with repeats. -/
def CommonAllocation (N t : ℕ → ℕ) (A : ℕ → (ℕ → ℂ) → ℝ) (z : ℝ) : Prop :=
  ∃ (S : Finset P1) (l : ℕ → P1 → ℕ) (η : ℝ), 0 < η ∧
    (∀ D, (↑(∑ p ∈ S, l D p) : ℝ) ≤ (1-η) * D) ∧
    ∀ᶠ n in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t n / 2, c i ≠ 0) → A n c ≤ z →
      T (N n) (t n) (t n / 2) c ∈
        Submodule.span ℂ (Set.range (spechtJets (N n) (t n) S (l (t n / 2))))

variable {N t : ℕ → ℕ} {A B : ℕ → (ℕ → ℂ) → ℝ} {z w : ℝ}
variable {φ : Point} {b : P1 → ℝ → ℝ} {g δ : ℝ}

theorem CommonAllocation.transfer (h : CommonAllocation N t A z)
    (hAB : ∀ᶠ n in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t n / 2, c i ≠ 0) → A n c ≤ B n c)
    (hw : w ≤ z) : CommonAllocation N t B w := by
  obtain ⟨S,l,η,hη,hl,he⟩ := h
  refine ⟨S,l,η,hη,hl,?_⟩
  filter_upwards [hAB,he] with n hn h c hc ha
  exact h c hc ((hn c hc).trans (ha.trans hw))

theorem FixedEstimate.common (h : FixedEstimate φ b N t) (hb : JetProfile b g)
    (hN : Tendsto N atTop atTop)
    (hst : ∀ᶠ n in atTop, 3*t n ≤ N n ∧ 0 < t n / 2)
    (hgrid : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, GridApprox φ b (N n) (t n) ε)
    (hδ : 0 < δ) :
    CommonAllocation N t (fun n c => formLog φ (N n) (t n) c / N n) (g-δ) := by
  let y := g-δ/2
  have hy : y < g := sub_lt_self _ (half_pos hδ)
  have hs := hb.share_sum_lt hy hN hst hgrid
  refine ⟨hb.eligible hy,allowedLength b y,1-∑ p ∈ hb.eligible hy, jetShare b y p,
    sub_pos.mpr hs,?_,?_⟩
  · intro D
    rw [sub_sub_cancel,mul_comm]
    exact hb.total_length_le hy D
  filter_upwards [hst,h (δ/2) (half_pos hδ)] with n hv he c hc hw
  apply hb.threshold_span hy hs hv.2 hc hv.1
  have hl := (abs_lt.mp (he c hc)).1
  change formLog φ (N n) (t n) c / N n ≤ g - δ at hw
  unfold y
  linarith

/-- A tail subsequence already suffices for the subsequential formulation. -/
theorem CommonAllocation.short (h : CommonAllocation N t A z) (c : ℕ → ℕ → ℂ)
    (hc : ∀ᶠ n in atTop, (∃ i ≤ t n / 2, c n i ≠ 0) ∧ A n (c n) ≤ z) :
    ∃ (S : Finset P1) (l : ℕ → P1 → ℕ) (η : ℝ) (f : ℕ → ℕ),
      StrictMono f ∧ 0 < η ∧ ∀ n,
        (↑(∑ p ∈ S, l n p) : ℝ) ≤ (1-η) * (↑(t (f n) / 2) : ℝ) ∧
        T (N (f n)) (t (f n)) (t (f n) / 2) (c (f n)) ∈
          Submodule.span ℂ (Set.range (spechtJets (N (f n)) (t (f n)) S (l n))) := by
  obtain ⟨S,l,η,hη,hl,he⟩ := h
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hc.and he)
  refine ⟨S,fun n => l (t (k+n) / 2),η,fun n => k+n,fun _ _ h => Nat.add_lt_add_left h _,hη,?_⟩
  intro n
  obtain ⟨⟨hn,ha⟩,hm⟩ := hk (k+n) (Nat.le_add_right k n)
  exact ⟨hl _,hm _ hn ha⟩

/-- Transfer to any dominating rank price with the supremal endpoint.
The chosen point depends only on the loss, not on the size or the input. -/
theorem common_of_sup {ι : Type*} [Nonempty ι] (Φ : ι → Point)
    (profile : ι → P1 → ℝ → ℝ) (top : ι → ℝ)
    (hb : ∀ i, JetProfile (profile i) (top i))
    (hN : Tendsto N atTop atTop)
    (hst : ∀ᶠ n in atTop, 3*t n ≤ N n ∧ 0 < t n / 2)
    (hgrid : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, GridApprox (Φ i) (profile i) (N n) (t n) ε)
    (he : ∀ i, FixedEstimate (Φ i) (profile i) N t)
    (hA : ∀ i, ∀ᶠ n in atTop, ∀ c : ℕ → ℂ, (∃ j ≤ t n / 2, c j ≠ 0) →
      formLog (Φ i) (N n) (t n) c / N n ≤ A n c)
    (hδ : 0 < δ) : CommonAllocation N t A (sSup (Set.range top) - δ) := by
  have ht : sSup (Set.range top) - δ/3 < sSup (Set.range top) := sub_lt_self _ (by positivity)
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := exists_lt_of_lt_csSup (Set.range_nonempty top) ht
  exact ((he i).common (hb i) hN hst (hgrid i) (half_pos hδ)).transfer (hA i) (by linarith)

end SpechtRankExponents
