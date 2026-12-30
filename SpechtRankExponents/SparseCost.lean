module

public import SpechtRankExponents.SparseCostBudget
public import SpechtRankExponents.SparseFinite

/-! Finite costs of sparse inputs. The support restriction is fixed before
the degree and the list, while the product is taken at the actual cost. -/
@[expose] public section
noncomputable section
open Finset SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents

variable {D : ℕ} {c : ℕ → ℂ} {b : P1 → ℝ → ℝ} {g y : ℝ}

namespace JetProfile

theorem cost_le_endpoint (hb : JetProfile b g)
    (hs : ∀ z, ∀ hz : z < g, (∑ p ∈ hb.eligible hz, jetShare b z p) < 1)
    (hD : 0 < D) (hc : ∃ i ≤ D, c i ≠ 0) :
    jetCost b D c ≤ occupiedMax D c (endpointPrice b D) := by
  let z := occupiedMax D c (endpointPrice b D)
  rcases lt_or_ge z g with hz|hz
  · apply (hb.threshold_iff hz (hs z hz) hD hc).mpr
    apply sparse_centerProduct_of_endpoints (hb.total_length_lt hz (hs z hz) hD).le
    exact fun i hi => (hb.endpointPrice_iff hz hD i).mp (le_occupiedMax _ hi)
  exact (jetCost_le_top hb hD c).trans hz

theorem sparse_cost_eq (hb : JetProfile b g)
    (hs : ∀ z, ∀ hz : z < g, (∑ p ∈ hb.eligible hz, jetShare b z p) < 1)
    (hy : y < g) (hD : 0 < D) (hc : ∃ i ≤ D, c i ≠ 0)
    (hw : ((coeffSupport D c).card : ℝ) ≤ hb.sparseFraction hy * D)
    (he : jetCost b D c ≤ y) :
    jetCost b D c = occupiedMax D c (endpointPrice b D) := by
  refine le_antisymm (hb.cost_le_endpoint hs hD hc) ((occupiedMax_le_iff hc).mpr ?_)
  have hz := he.trans_lt hy
  have ha := (hb.threshold_iff hz (hs _ hz) hD hc).mp le_rfl
  have hi := (sparse_centerProduct_iff (hb.total_length_lt hz (hs _ hz) hD).le
    (hb.sparse_budget hz hy he hw)).mp ha
  exact fun i hj => (hb.endpointPrice_iff hz hD i).mpr (hi i hj)

end JetProfile

namespace Block

variable {φ : Point} {α ε : ℝ}

theorem cost_le_endpoint (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hD : 0 < D) (hc : ∃ i ≤ D, c i ≠ 0) :
    jetCost (envelope φ α) D c ≤ occupiedMax D c (endpointPrice (envelope φ α) D) :=
  (jet_profile φ ha ha').cost_le_endpoint (fun _ => shares φ ha ha') hD hc

theorem sparse_cost_alternative (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ D : ℕ, 0 < D → ∀ c : ℕ → ℂ, (∃ i ≤ D, c i ≠ 0) →
      ((coeffSupport D c).card : ℝ) ≤ κ * D →
      let E := jetCost (envelope φ α) D c
      let M := occupiedMax D c (endpointPrice (envelope φ α) D)
      let g := envelope φ α none 1
      E = M ∨ g - ε < E ∧ E ≤ M ∧ M ≤ g := by
  have hb := jet_profile φ ha ha'
  have hy := sub_lt_self (envelope φ α none 1) hε
  refine ⟨hb.sparseFraction hy,hb.sparseFraction_pos hy (shares φ ha ha' hy),?_⟩
  intro D hD c hc hw
  rcases le_or_gt (jetCost (envelope φ α) D c) (envelope φ α none 1 - ε) with he|he
  · exact Or.inl (hb.sparse_cost_eq (fun _ => shares φ ha ha') hy hD hc hw he)
  exact Or.inr ⟨he,cost_le_endpoint φ ha ha' hD hc,
    (occupiedMax_le_iff hc).mpr fun i _ => hb.endpointPrice_le_top hD i⟩

theorem sparse_cost (ha : 0 < α) (ha' : α ≤ 1/3) (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ D : ℕ, 0 < D → ∀ c : ℕ → ℂ, (∃ i ≤ D, c i ≠ 0) →
      ((coeffSupport D c).card : ℝ) ≤ κ * D →
      |jetCost (envelope φ α) D c - occupiedMax D c (endpointPrice (envelope φ α) D)| < ε := by
  obtain ⟨κ,hκ,h⟩ := sparse_cost_alternative φ ha ha' hε
  refine ⟨κ,hκ,?_⟩
  intro D hD c hc hw
  rcases h D hD c hc hw with he|⟨he,hl,hu⟩
  · rwa [he, sub_self, abs_zero]
  rw [abs_lt]
  constructor <;> linarith

end Block
end SpechtRankExponents
