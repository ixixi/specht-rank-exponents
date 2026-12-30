module

public import SpechtRankExponents.SparseFinite
public import SpechtRankExponents.SpechtJets
public import SpechtRankExponents.TruncPrefix

/-! The endpoint coordinates and transfer of the finite bound to the stable
Specht space. The endpoint identities themselves need no stability assumption. -/
@[expose] public section
noncomputable section
open Finset SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents

variable {D i N t : ℕ} {c : ℕ → ℂ} {S : Finset P1} {l : P1 → ℕ}

theorem jet_infty (hi : i ≤ D) : jet D none i = central (D-i) := by
  funext j
  simp only [jet, central, show i+j=D ↔ j=D-i by omega]

theorem harmonicJet_endpoints (N : ℕ) (hi : i ≤ t/2) :
    harmonicJet N t (some 0) i = F N t i ∧
      harmonicJet N t none i = F N t (t/2-i) := by
  rw [harmonicJet, harmonicJet, jet_origin, jet_infty hi]
  exact ⟨central_form _ hi, central_form _ (Nat.sub_le _ _)⟩

theorem mem_spechtJets_span_iff (hN : 3*t ≤ N) :
    T N t (t/2) c ∈ Submodule.span ℂ (Set.range (spechtJets N t S l)) ↔
      functional (t/2) c ∈ Submodule.span ℂ (Set.range (jets (t/2) S l)) := by
  rw [spechtJets_eq, Set.range_comp, ← Submodule.map_span, ← toSpecht_functional]
  refine ⟨fun h => ?_,fun h => Submodule.mem_map_of_mem h⟩
  obtain ⟨v,hv,he⟩ := Submodule.mem_map.mp h
  exact (toSpecht_injective hN he) ▸ hv

theorem sparse_specht_bound (hN : 3*t ≤ N) (hk : (∑ p ∈ S, l p) ≤ t/2+1)
    (hm : T N t (t/2) c ∈ Submodule.span ℂ (Set.range (spechtJets N t S l))) :
    let w := (interiorSupport (t/2) (if some 0 ∈ S then l (some 0) else 0)
      (if none ∈ S then l none else 0) c).card
    w = 0 ∨ t/2+1-(∑ p ∈ S, l p) <
      (S.filter (fun p => p ≠ some 0 ∧ p ≠ none ∧ 0 < l p)).card * w :=
  sparse_span_bound hk ((mem_spechtJets_span_iff hN).mp hm)

theorem sparse_specht_iff (hN : 3*t ≤ N) (hk : (∑ p ∈ S, l p) ≤ t/2+1)
    (hr : (S.filter (fun p => p ≠ some 0 ∧ p ≠ none ∧ 0 < l p)).card *
      (coeffSupport (t/2) c).card ≤ t/2+1-(∑ p ∈ S, l p)) :
    T N t (t/2) c ∈ Submodule.span ℂ (Set.range (spechtJets N t S l)) ↔
      ∀ i ∈ coeffSupport (t/2) c, (i < if some 0 ∈ S then l (some 0) else 0) ∨
        (t/2-i < if none ∈ S then l none else 0) :=
  (mem_spechtJets_span_iff hN).trans (sparse_span_iff hk hr)

end SpechtRankExponents
