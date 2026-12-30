module

public import SpechtRankExponents.JetSpan

/-! Support on the finite coefficient window, with arbitrary tails allowed. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace SpechtRankExponents

def coeffSupport (D : ℕ) (c : ℕ → ℂ) : Finset ℕ :=
  (range (D+1)).filter (fun i => c i ≠ 0)

def interiorSupport (D e f : ℕ) (c : ℕ → ℂ) : Finset ℕ :=
  (coeffSupport D c).filter (fun i => e ≤ i ∧ i+f ≤ D)

variable {D i e f : ℕ} {c : ℕ → ℂ}

theorem mem_coeffSupport : i ∈ coeffSupport D c ↔ i ≤ D ∧ c i ≠ 0 := by
  simp [coeffSupport]

theorem coeffSupport_nonempty : (coeffSupport D c).Nonempty ↔ ∃ i ≤ D, c i ≠ 0 := by
  simp [Finset.Nonempty, mem_coeffSupport]

theorem mem_interiorSupport :
    i ∈ interiorSupport D e f c ↔ e ≤ i ∧ i+f ≤ D ∧ c i ≠ 0 := by
  simp only [interiorSupport, mem_filter, mem_coeffSupport]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2⟩, fun h => ⟨⟨by omega,h.2.2⟩,h.1,h.2.1⟩⟩

theorem interiorSupport_subset : interiorSupport D e f c ⊆ coeffSupport D c :=
  filter_subset _ _

end SpechtRankExponents
