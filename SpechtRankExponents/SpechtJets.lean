module

public import SpechtRankExponents.JetSpan
public import SpechtRankSeparation.BlockBasis

/-! The dual criterion in the actual space of harmonic trilinear forms. -/
@[expose] public section
noncomputable section
open Polynomial Finset Module SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents
variable {N t k : ℕ} {g : ℂ[X]} {c : ℕ → ℂ} {S : Finset P1} {l : P1 → ℕ}

def toSpecht (N t : ℕ) : Dual ℂ (Form (t/2)) →ₗ[ℂ] CForm N t where
  toFun u := ∑ j, u (degreeLT.basis ℂ (t/2+1) j) • F N t j
  map_add' u v := by
    simp only [LinearMap.add_apply,add_smul,sum_add_distrib]
  map_smul' a u := by
    simp only [LinearMap.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

theorem toSpecht_functional (N t : ℕ) (c : ℕ → ℂ) :
    toSpecht N t (functional (t/2) c) = T N t (t/2) c := by
  funext x y z
  simp only [toSpecht,LinearMap.coe_mk,AddHom.coe_mk,functional_basis,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,T]
  exact Fin.sum_univ_eq_sum_range (fun j => c j * F N t j x y z) _

theorem toSpecht_injective (hN : 3*t ≤ N) : Function.Injective (toSpecht N t) := by
  have hi : LinearIndependent ℂ (fun j : Fin (t/2+1) => F N t j) :=
    (flag_independent hN).map' (Invariants N t).subtype
      (LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype _))
  intro u v huv
  have he := hi.fintypeLinearCombination_injective
    (a₁ := fun j => u (degreeLT.basis ℂ (t/2+1) j))
    (a₂ := fun j => v (degreeLT.basis ℂ (t/2+1) j)) huv
  exact (degreeLT.basis ℂ (t/2+1)).ext (fun j => congrFun he j)

/-- The first l(p) Taylor coefficients at every p in S. -/
def spechtJets (N t : ℕ) (S : Finset P1) (l : P1 → ℕ) (a : Slot S l) : CForm N t :=
  T N t (t/2) (jet (t/2) a.1 a.2)

theorem spechtJets_eq (N t : ℕ) (S : Finset P1) (l : P1 → ℕ) :
    spechtJets N t S l = toSpecht N t ∘ jets (t/2) S l := by
  funext a
  exact (toSpecht_functional N t (jet (t/2) a.1 a.2)).symm

theorem spechtJets_independent (hN : 3*t ≤ N) (hl : ∑ p ∈ S, l p ≤ t/2+1) :
    LinearIndependent ℂ (spechtJets N t S l) := by
  rw [spechtJets_eq]
  exact (jets_independent hl).map' _ (LinearMap.ker_eq_bot.mpr (toSpecht_injective hN))

theorem spechtJets_span (N : ℕ) (c : ℕ → ℂ) (hl : t/2+1 ≤ ∑ p ∈ S, l p) :
    T N t (t/2) c ∈ Submodule.span ℂ (Set.range (spechtJets N t S l)) := by
  rw [spechtJets_eq,Set.range_comp,← Submodule.map_span,jets_span hl,
    ← toSpecht_functional]
  exact Submodule.mem_map_of_mem (Submodule.mem_top)

/-- Both directions hold for any coefficients. Only independence of the flag is needed. -/
theorem annihilates_iff_spechtJets (hN : 3*t ≤ N) (hk : k ≤ t/2) (hg : g ≠ 0)
    (hgk : g.natDegree ≤ k) :
    Annihilates (t/2) c k g ↔ T N t (t/2) c ∈ Submodule.span ℂ
      (Set.range (spechtJets N t (centers k g) (ordAt k g))) := by
  rw [annihilates_iff_span hk hg hgk, spechtJets_eq,Set.range_comp,← Submodule.map_span,
    ← toSpecht_functional]
  refine ⟨fun h => Submodule.mem_map_of_mem h,fun h => ?_⟩
  obtain ⟨v,hv,he⟩ := Submodule.mem_map.mp h
  exact (toSpecht_injective hN he) ▸ hv

end SpechtRankExponents
