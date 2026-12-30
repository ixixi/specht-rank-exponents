module

public import SpechtRankExponents.Residue
public import SpechtRankExponents.MinimalBound

/-! The list is fixed before choosing the field, valuation and polynomial. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents

theorem minimal_valuation_list {ρ : ℝ} (hρ : 0 < ρ) (d : ℕ) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ (c : ℕ → ℂ) (m : ℕ),
      ((m*d : ℕ) : ℝ) ≤ (1-ρ)*D → m*d ≤ D → m*d+d ≤ D+1 →
      ∃ s : Finset (ℕ × ℂ[X]), s.card ≤ ⌊1/ρ⌋₊ ∧
        (∀ x, x ∈ s ↔ x.2.Monic ∧ MinimalAnnihilator D c x.1 x.2 ∧
          x.1 ≤ m*d ∧ (centers x.1 x.2).card ≤ d) ∧
        ∀ {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] [Algebra ℂ K]
          (v : Valuation K Γ), (∀ a : ℂ, v (algebraMap ℂ K a) ≤ 1) →
          ∀ (f : K[X]) (b : Γ), f.natDegree ≤ d → (∀ j, v (f.coeff j) ≤ 1) →
          (∃ j, v (f.coeff j) = 1) → b < 1 →
          (∀ j ≤ D-m*d, v (valMeasurement (m*d) (f^m) c j) ≤ b) →
          (∃ x ∈ s, Residue.dividesReduction v (m*d) (f^m) x.1 x.2) ∧
          ∀ x ∈ s, Residue.dividesReduction v (m*d) (f^m) x.1 x.2 →
            ∀ p, ∀ i < ordAt x.1 x.2 p, v (valJet (m*d) (f^m) p i) ≤ b := by
  obtain ⟨D₀,h⟩ := minimal_list hρ d
  refine ⟨D₀, fun D hD c m hm hr hslack => ?_⟩
  obtain ⟨s,hcard,hs,hcover⟩ := h D hD c (m*d) hm
  refine ⟨s,hcard,hs,?_⟩
  intro K Γ _ _ _ v hc f b hf hn hu hb hmeas
  refine residue_bound v hc s ?_ (fun F => hcover _ F le_rfl) hr hslack hf hn hu hb hmeas
  intro x hx
  obtain ⟨_,hmin,hk,_⟩ := (hs x).mp hx
  exact ⟨hmin,hk⟩

end SpechtRankExponents
