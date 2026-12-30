module

public import SpechtRankExponents.SparseLimitShift

/-! From individual spectral costs to their supremum. The support
threshold is chosen before the degree and before the coefficients. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Filter Topology Real

namespace SpechtRankExponents
open Block

def SparseApprox (A : ℕ → (ℕ → ℂ) → ℝ) (L : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧
    ∀ᶠ D : ℕ in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ D, c i ≠ 0) →
      ((coeffSupport D c).card : ℝ) ≤ κ * D →
      |A D c - occupiedMax D c (fun i => L ((i:ℝ)/D))| < ε

namespace Net

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] {Φ : Ω → Point} {α : ℝ}

/-- Each point is dominated by a single representative on the finite
list, for both endpoint values and the cost of every coefficient vector. -/
theorem sparse_sup_of_fixed (hc : Pointwise Φ) (hd : Duality Φ)
    (ha : 0 < α) (ha' : α ≤ 1/3)
    (he : ∀ x, SparseApprox (jetCost (envelope (Φ x) α)) (endpointProfile (Φ x) α)) :
    SparseApprox (fun D c => ⨆ x, jetCost (envelope (Φ x) α) D c) (endpointSup Φ α) := by
  have hn := hd.nonempty
  intro ε hε
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨S,hS⟩ := profile_net hc ha ha' hδ
  obtain ⟨x,hx,_⟩ := hS (Classical.choice hn)
  choose κ hk h using fun y => he y (ε/3) hδ
  obtain ⟨q,_,hq⟩ := S.exists_min_image κ ⟨x,hx⟩
  refine ⟨κ q,hk q,?_⟩
  have hall := (eventually_all_finset S).mpr (fun y _ => h y)
  filter_upwards [hall,eventually_gt_atTop 0] with D hD hd' c hne hw
  let L := fun i : ℕ => endpointSup Φ α ((i:ℝ)/D)
  let V := fun x (i : ℕ) => endpointProfile (Φ x) α ((i:ℝ)/D)
  let E := fun x => jetCost (envelope (Φ x) α) D c
  have herr (z : Ω) (hz : z ∈ S) : |E z - occupiedMax D c (V z)| < ε/3 :=
    hD z hz c hne (hw.trans (mul_le_mul_of_nonneg_right (hq z hz) (Nat.cast_nonneg D)))
  have hp (z : Ω) := jet_profile (Φ z) ha ha'
  have hu : (⨆ y, E y) ≤ occupiedMax D c L + 2*(ε/3) := by
    refine ciSup_le fun y => ?_
    obtain ⟨z,hz,hyz⟩ := hS y
    have hb : E y ≤ E z + ε/3 := cost_compare (hp y) (hp z) hd' hyz c
    have hm : occupiedMax D c (V z) ≤ occupiedMax D c L :=
      (occupiedMax_le_iff hne).mpr fun i hi =>
        (le_endpointSup Φ α _ z).trans (le_occupiedMax L hi)
    linarith [(abs_lt.mp (herr z hz)).2]
  have hl : occupiedMax D c L ≤ (⨆ y, E y) + 2*(ε/3) := by
    refine (occupiedMax_le_iff hne).mpr fun i hi => ciSup_le fun y => ?_
    obtain ⟨z,hz,hyz⟩ := hS y
    have hu' : E z ≤ ⨆ x, E x := le_ciSup (cost_bdd Φ hp hd' c) z
    have hb : V y i ≤ V z i + ε/3 :=
      endpoint_compare hyz (nat_div_mem_unit hd' (mem_coeffSupport.mp hi).1)
    change V y i ≤ _
    linarith [(abs_lt.mp (herr z hz)).1, le_occupiedMax (V z) hi]
  change |(⨆ y, E y) - occupiedMax D c L| < ε
  rw [abs_lt]
  constructor <;> linarith

end Net
end SpechtRankExponents
