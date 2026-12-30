module

public import SpechtRankExponents.AlgebraicUniform

/-! A single algebraic set of centres, with one rule for assigning lengths,
works for all inputs of sufficiently low ordinary rank. -/
@[expose] public section
noncomputable section
open Finset Filter SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents

/-- Require the witnesses in the common allocation to be algebraic. -/
def AlgebraicAllocation (N t : ℕ → ℕ) (A : ℕ → (ℕ → ℂ) → ℝ) (z : ℝ) : Prop :=
  ∃ (S : Finset P1) (l : ℕ → P1 → ℕ) (η : ℝ), (∀ p ∈ S, IsAlgPoint p) ∧ 0 < η ∧
    (∀ D, (↑(∑ p ∈ S, l D p) : ℝ) ≤ (1-η) * D) ∧
    ∀ᶠ n in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t n / 2, c i ≠ 0) → A n c ≤ z →
      T (N n) (t n) (t n / 2) c ∈
        Submodule.span ℂ (Set.range (spechtJets (N n) (t n) S (l (t n / 2))))

variable {N t : ℕ → ℕ} {A B : ℕ → (ℕ → ℂ) → ℝ} {z w : ℝ}

theorem AlgebraicAllocation.common (h : AlgebraicAllocation N t A z) :
    CommonAllocation N t A z := by
  obtain ⟨S,l,η,_,hη,hl,he⟩ := h
  exact ⟨S,l,η,hη,hl,he⟩

theorem AlgebraicAllocation.transfer (h : AlgebraicAllocation N t A z)
    (hAB : ∀ᶠ n in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t n / 2, c i ≠ 0) → A n c ≤ B n c + (z-w)) :
    AlgebraicAllocation N t B w := by
  obtain ⟨S,l,η,hS,hη,hl,he⟩ := h
  refine ⟨S,l,η,hS,hη,hl,?_⟩
  filter_upwards [hAB,he] with n hn h c hc ha
  exact h c hc ((hn _ hc).trans (by linarith))

namespace JetEnvelope
variable {Ω : Type*} [Nonempty Ω] {b : Ω → P1 → ℝ → ℝ} {g : Ω → ℝ} {δ : ℝ}

theorem algebraic_common (hb : JetEnvelope b g)
    (hd : Tendsto (fun n => t n / 2) atTop atTop)
    (hN : ∀ᶠ n in atTop, 3*t n ≤ N n)
    (hv : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop,
      VariationalError b (t n/2) (Binary.rankRate (N n) (t n)) e)
    (hδ : 0 < δ) :
    AlgebraicAllocation N t (fun n => Binary.rankRate (N n) (t n)) ((⨆ φ, g φ)-δ) := by
  let y := (⨆ φ, g φ)-δ/2
  have ht : y < ⨆ φ, g φ := sub_lt_self _ (half_pos hδ)
  obtain ⟨_,⟨φ,rfl⟩,hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty g) ht
  have hs := hb.shares φ y hy
  let S := (hb.profile φ).eligible hy
  obtain ⟨D₀,hD₀⟩ := (hb.profile φ).algebraic_span_test hy hs
  refine ⟨S.filter IsAlgPoint, allowedLength (b φ) y, 1-∑ p ∈ S, jetShare (b φ) y p,
    fun _ hp => (mem_filter.mp hp).2, sub_pos.mpr hs, ?_, ?_⟩
  · intro D
    rw [sub_sub_cancel,mul_comm]
    refine le_trans ?_ ((hb.profile φ).total_length_le hy D)
    exact Nat.cast_le.mpr (sum_le_sum_of_subset (filter_subset _ _))
  filter_upwards [hd.eventually (eventually_ge_atTop D₀), hd.eventually (eventually_gt_atTop 0),
    hN, hv (δ/2) (half_pos hδ)] with n hn hp hn' he c hc ha
  apply hD₀ (t n) hn hp c hc _ (N n) hn'
  intro σ
  have hl := (abs_lt.mp (he _ (conjugate_nonzero σ hc))).1
  rw [Binary.rankRate_conjugate] at hl
  refine (hb.cost_le_sup hp (σ ∘ c) φ).trans ?_
  change Binary.rankRate (N n) (t n) c ≤ (⨆ φ, g φ)-δ at ha
  unfold y
  linarith

end JetEnvelope
end SpechtRankExponents
