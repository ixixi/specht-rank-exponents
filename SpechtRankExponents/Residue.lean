module

public import SpechtRankExponents.ResidueRigidity
public import SpechtRankExponents.ResidueField

/-! The valuation estimate used for the finite inverse theorem. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] [Algebra ℂ K]
variable {d m D : ℕ} {f : K[X]} {c : ℕ → ℂ} {b : Γ}

/-- A measurement bound strictly below one selects a minimal divisor of
the reduced power. Every such divisor has the same low-jet bound.
It suffices that the products fit in degree D+1. -/
theorem residue_bound (v : Valuation K Γ) (hc : ∀ a : ℂ, v (algebraMap ℂ K a) ≤ 1)
    (s : Finset (ℕ × ℂ[X]))
    (hs : ∀ x ∈ s, MinimalAnnihilator D c x.1 x.2 ∧ x.1 ≤ m*d)
    (hcover : ∀ F : ℂ[X], F ≠ 0 → Annihilates D c (m*d) F →
      (centers (m*d) F).card ≤ d → ∃ x ∈ s, FormDvd x.1 x.2 (m*d) F)
    (hr : m*d ≤ D) (hD : m*d+d ≤ D+1) (hf : f.natDegree ≤ d)
    (hn : ∀ j, v (f.coeff j) ≤ 1) (hu : ∃ j, v (f.coeff j) = 1)
    (hb : b < 1) (hmeas : ∀ j ≤ D-m*d, v (valMeasurement (m*d) (f^m) c j) ≤ b) :
    (∃ x ∈ s, Residue.dividesReduction v (m*d) (f^m) x.1 x.2) ∧
      ∀ x ∈ s, Residue.dividesReduction v (m*d) (f^m) x.1 x.2 →
        ∀ p, ∀ i < ordAt x.1 x.2 p, v (valJet (m*d) (f^m) p i) ≤ b := by
  constructor
  · apply Residue.cover v hc s _ hcover hr hf hn hu (fun j hj => (hmeas j hj).trans_lt hb)
    intro x hx
    obtain ⟨hg,hk⟩ := hs x hx
    exact ⟨hg.1,hg.2.1.2.1,hk⟩
  · intro x hx hred
    obtain ⟨hg,hk⟩ := hs x hx
    exact Residue.rigidity v hc hg hk hr hD hf hn hu hred hmeas

/-- Initial coefficient bounds at all roots of one selected annihilator. -/
theorem valuation_inverse (v : Valuation K Γ) (hc : ∀ a : ℂ, v (algebraMap ℂ K a) ≤ 1)
    (s : Finset (ℕ × ℂ[X]))
    (hs : ∀ x ∈ s, MinimalAnnihilator D c x.1 x.2 ∧ x.1 ≤ m*d)
    (hcover : ∀ F : ℂ[X], F ≠ 0 → Annihilates D c (m*d) F →
      (centers (m*d) F).card ≤ d → ∃ x ∈ s, FormDvd x.1 x.2 (m*d) F)
    (hr : m*d+d ≤ D) (hm : 0 < m) (hf : f.natDegree ≤ d)
    (hn : ∀ j, v (f.coeff j) ≤ 1) (hu : ∃ j, v (f.coeff j) = 1)
    (hb : b < 1) (hmeas : ∀ j ≤ D-m*d, v (valMeasurement (m*d) (f^m) c j) ≤ b)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hmd : ((m*d : ℕ) : ℝ) ≤ (1-ρ)*D) (hD : (d : ℝ)^2 ≤ ρ*D) :
    ∃ x ∈ s, ∀ p i, i*D < d*ordAt x.1 x.2 p → v (valJet d f p i)^m ≤ b := by
  obtain ⟨⟨x,hx,hred⟩,hbound⟩ := residue_bound v hc s hs hcover
    (by omega) (by omega) hf hn hu hb hmeas
  exact ⟨x,hx,fun p _ hi => valJet_initial v (val_complex_nat_unit v hc) hρ hρ'
    hmd hD hm hf p (hbound x hx hred p) hi⟩

end SpechtRankExponents
