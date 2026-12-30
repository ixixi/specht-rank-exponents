module

public import SpechtRankExponents.EndpointLimit
public import SpechtRankExponents.ProfileConcavity
public import Mathlib.Analysis.Convex.Function

/-! Location of the maximum of the individual-coordinate exponent. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents.Block

variable {α s : ℝ}

theorem firstTop_endpoints (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) :
    firstTop φ α (some 0) ≤ 1 - firstTop φ α none := by
  rw [le_sub_iff_add_le]
  simpa using sum_firstTop_le φ ha ha' {some 0,none}

theorem endpointProfile_le (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    endpointProfile φ α s ≤ envelope φ α none 1 := by
  have hb := jet_profile φ ha ha'
  exact (min_le_left _ _).trans
    ((hb.mono (some 0) hs ⟨zero_le_one,le_rfl⟩ hs.2).trans_eq (hb.top _))

/-- The maximizing interval may reduce to one point. -/
theorem endpointProfile_top_iff (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    endpointProfile φ α s = envelope φ α none 1 ↔
      s ∈ Set.Icc (firstTop φ α (some 0)) (1 - firstTop φ α none) := by
  have hb := jet_profile φ ha ha'
  have hl := (hb.mono (some 0) hs ⟨zero_le_one,le_rfl⟩ hs.2).trans_eq (hb.top _)
  have hr := hb.mono none (endpoint_complement hs) ⟨zero_le_one,le_rfl⟩
    (endpoint_complement hs).2
  rw [Set.mem_Icc,le_sub_comm,firstTop_le_iff φ ha ha' _ hs,
    firstTop_le_iff φ ha ha' _ (endpoint_complement hs)]
  constructor
  · intro he
    exact ⟨le_antisymm hl (he.ge.trans (min_le_left _ _)),
      le_antisymm hr (he.ge.trans (min_le_right _ _))⟩
  · rintro ⟨h₁,h₂⟩
    simp [endpointProfile,h₁,h₂]

theorem endpointProfile_left (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hs : s ∈ Set.Icc (0:ℝ) (firstTop φ α (some 0))) :
    endpointProfile φ α s = envelope φ α (some 0) s := by
  have hb := jet_profile φ ha ha'
  have hu : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1,hs.2.trans (firstTop_mem φ ha ha' _).2⟩
  have he := (firstTop_le_iff φ ha ha' none (endpoint_complement hu)).mp
    (le_sub_comm.mp (hs.2.trans (firstTop_endpoints φ ha ha')))
  exact min_eq_left ((hb.mono (some 0) hu ⟨zero_le_one,le_rfl⟩ hu.2).trans_eq
    ((hb.top _).trans he.symm))

theorem endpointProfile_right (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hs : s ∈ Set.Icc (1 - firstTop φ α none) 1) :
    endpointProfile φ α s = envelope φ α none (1-s) := by
  have hb := jet_profile φ ha ha'
  have hl := (firstTop_endpoints φ ha ha').trans hs.1
  have hu : s ∈ Set.Icc (0:ℝ) 1 := ⟨(firstTop_mem φ ha ha' _).1.trans hl,hs.2⟩
  have he := (firstTop_le_iff φ ha ha' (some 0) hu).mp hl
  exact min_eq_right ((hb.mono none (endpoint_complement hu) ⟨zero_le_one,le_rfl⟩
    (endpoint_complement hu).2).trans_eq he.symm)

theorem endpointProfile_strictMonoOn (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) :
    StrictMonoOn (endpointProfile φ α) (Set.Icc 0 (firstTop φ α (some 0))) := by
  intro s hs t ht hst
  rw [endpointProfile_left φ ha ha' hs,endpointProfile_left φ ha ha' ht]
  exact envelope_strictMonoOn φ ha ha' _ hs ht hst

theorem endpointProfile_strictAntiOn (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) :
    StrictAntiOn (endpointProfile φ α) (Set.Icc (1 - firstTop φ α none) 1) := by
  intro s hs t ht hst
  rw [endpointProfile_right φ ha ha' ht,endpointProfile_right φ ha ha' hs]
  exact envelope_strictMonoOn φ ha ha' none
    ⟨sub_nonneg.mpr ht.2,sub_le_comm.mp ht.1⟩ ⟨sub_nonneg.mpr hs.2,sub_le_comm.mp hs.1⟩
    (sub_lt_sub_left hst _)

theorem endpointProfile_concave (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) :
    ConcaveOn ℝ (Set.Icc 0 1) (endpointProfile φ α) := by
  have hr := envelope_concave φ ha ha' none
  have hc : ConcaveOn ℝ (Set.Icc 0 1) (fun x => envelope φ α none (1-x)) := by
    refine ⟨hr.1,?_⟩
    intro x hx y hy a b ha hb hab
    have h := hr.2 (endpoint_complement hx) (endpoint_complement hy) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    rwa [show 1 - (a*x + b*y) = a*(1-x) + b*(1-y) by linarith]
  exact (envelope_concave φ ha ha' (some 0)).inf hc

end SpechtRankExponents.Block

namespace SpechtRankExponents.Net

open Block

variable {Ω : Type*} {Φ : Ω → Point} {α : ℝ}

/-- Taking a supremum over spectral points preserves the maximal value.
Continuity supplies an attaining order without a common maximizing interval. -/
theorem endpointSup_max [TopologicalSpace Ω] [CompactSpace Ω]
    (hc : Pointwise Φ) (hd : Duality Φ) (ha : 0 < α) (ha' : α ≤ 1/3) :
    IsGreatest (endpointSup Φ α '' Set.Icc 0 1) (⨆ x, envelope (Φ x) α none 1) := by
  have hn := hd.nonempty
  have hu (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      endpointSup Φ α s ≤ ⨆ x, envelope (Φ x) α none 1 := by
    refine ciSup_le fun x => (endpointProfile_le (Φ x) ha ha' hs).trans
      (le_ciSup (f := fun y => envelope (Φ y) α none 1) ⟨1,?_⟩ x)
    rintro _ ⟨y,rfl⟩
    exact (envelope_bounds _ _ _ _).2
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (endpointSup_continuous hc hd ha ha')
  refine ⟨⟨s,hs,le_antisymm (hu s hs) (ciSup_le fun x => ?_)⟩,?_⟩
  · have hm := firstTop_mem (Φ x) ha ha' (some 0)
    have he := (endpointProfile_top_iff (Φ x) ha ha' hm).mpr
      ⟨le_rfl,firstTop_endpoints (Φ x) ha ha'⟩
    exact he.ge.trans ((le_endpointSup Φ α _ x).trans (hmax hm))
  · rintro _ ⟨u,hu',rfl⟩
    exact hu u hu'

end SpechtRankExponents.Net
