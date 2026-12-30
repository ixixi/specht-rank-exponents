module

public import SpechtRankExponents.Variational

/-! The two endpoint profiles at complementary orders. A finite comparison
of spectral points works for both orders simultaneously. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Filter Topology Real

namespace SpechtRankExponents.Block

variable {α s ε : ℝ} {φ ψ : Point}

/-- The exponent of one coordinate at a fixed spectral point. -/
def endpointProfile (φ : Point) (α s : ℝ) : ℝ :=
  min (envelope φ α (some 0) s) (envelope φ α none (1-s))

theorem endpoint_complement (hs : s ∈ Set.Icc (0:ℝ) 1) : 1-s ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩

theorem endpoint_compare
    (h : ∀ p u, u ∈ Set.Icc (0:ℝ) 1 → envelope ψ α p u ≤ envelope φ α p u + ε)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    endpointProfile ψ α s ≤ endpointProfile φ α s + ε :=
  (min_le_min (h _ s hs) (h _ _ (endpoint_complement hs))).trans_eq
    (min_add_add_right _ _ _)

theorem endpoint_min_error {a b c d : ℝ} (hac : |a-c| < ε) (hbd : |b-d| < ε) :
    |min a b - min c d| < ε := by
  rw [abs_lt] at hac hbd ⊢
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    rcases le_total c d with hu|hu
    · rwa [min_eq_left hu]
    · rw [min_eq_right hu]
      constructor <;> linarith
  · rw [min_eq_right h]
    rcases le_total c d with hu|hu
    · rw [min_eq_left hu]
      constructor <;> linarith
    · rwa [min_eq_right hu]

theorem endpointProfile_continuous (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) :
    ContinuousOn (endpointProfile φ α) (Set.Icc 0 1) := by
  apply UniformContinuousOn.continuousOn
  refine Metric.uniformContinuousOn_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,h⟩ := (jet_profile φ ha ha').uniform hε
  refine ⟨δ,hδ,fun s hs u hu hsu => ?_⟩
  rw [Real.dist_eq] at hsu ⊢
  apply endpoint_min_error (h _ _ hs _ hu hsu)
  apply h _ _ (endpoint_complement hs) _ (endpoint_complement hu)
  rwa [sub_sub_sub_cancel_left,abs_sub_comm]

end SpechtRankExponents.Block

namespace SpechtRankExponents.Net
open Block
variable {Ω : Type*} {Φ : Ω → Point} {α : ℝ}

/-- First take a minimum at each spectral point, then the supremum. -/
def endpointSup (Φ : Ω → Point) (α s : ℝ) : ℝ := ⨆ x, endpointProfile (Φ x) α s

theorem le_endpointSup (Φ : Ω → Point) (α s : ℝ) (x : Ω) :
    endpointProfile (Φ x) α s ≤ endpointSup Φ α s := by
  refine le_ciSup (f := fun y => endpointProfile (Φ y) α s) ⟨1,?_⟩ x
  rintro _ ⟨y,rfl⟩
  exact (min_le_left _ _).trans (envelope_bounds _ _ _ _).2

theorem endpointSup_continuous [TopologicalSpace Ω] [CompactSpace Ω]
    (hc : Pointwise Φ) (hd : Duality Φ) (ha : 0 < α) (ha' : α ≤ 1/3) :
    ContinuousOn (endpointSup Φ α) (Set.Icc 0 1) := by
  have hn := hd.nonempty
  apply UniformContinuousOn.continuousOn
  refine Metric.uniformContinuousOn_iff.mpr fun ε hε => ?_
  have he : 0 < ε/3 := by positivity
  obtain ⟨S,hS⟩ := profile_net hc ha ha' he
  obtain ⟨x,hx,_⟩ := hS (Classical.choice hn)
  choose δ hδ h using fun y => Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (endpointProfile_continuous (Φ y) ha ha')) (ε/3) he
  obtain ⟨q,_,hq⟩ := S.exists_min_image δ ⟨x,hx⟩
  have aux : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1, dist s u < δ q →
      endpointSup Φ α s ≤ endpointSup Φ α u + 2*(ε/3) := by
    intro s hs u hu hsu
    refine ciSup_le fun y => ?_
    obtain ⟨z,hz,hyz⟩ := hS y
    have hz' := h z s hs u hu (hsu.trans_le (hq z hz))
    rw [Real.dist_eq,abs_lt] at hz'
    linarith [endpoint_compare hyz hs, le_endpointSup Φ α u z]
  refine ⟨δ q,hδ q,fun s hs u hu hsu => ?_⟩
  have h₁ := aux s hs u hu hsu
  have h₂ := aux u hu s hs (by rwa [dist_comm])
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end SpechtRankExponents.Net
