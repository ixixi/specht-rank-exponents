module

public import SpechtRankExponents.SparseFiniteSupport
public import SpechtRankExponents.ThresholdSlots

/-! Finite endpoint prices. The order needed to include a coordinate is
one more than its index, clipped at the degree for the top value. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace SpechtRankExponents

def shiftedOrder (D i : ℕ) : ℝ := (↑(min (i+1) D) : ℝ) / D

def endpointPrice (b : P1 → ℝ → ℝ) (D i : ℕ) : ℝ :=
  min (b (some 0) (shiftedOrder D i)) (b none (shiftedOrder D (D-i)))

def occupiedMax (D : ℕ) (c : ℕ → ℂ) (v : ℕ → ℝ) : ℝ :=
  ⨆ i : ↥(coeffSupport D c), v i.val

variable {D i : ℕ} {c : ℕ → ℂ} {v : ℕ → ℝ} {b : P1 → ℝ → ℝ} {g y : ℝ}

theorem le_occupiedMax (v : ℕ → ℝ) (hi : i ∈ coeffSupport D c) :
    v i ≤ occupiedMax D c v :=
  le_ciSup (f := fun j : ↥(coeffSupport D c) => v j.val) (Set.finite_range _).bddAbove ⟨i,hi⟩

theorem occupiedMax_le_iff (hc : ∃ i ≤ D, c i ≠ 0) :
    occupiedMax D c v ≤ y ↔ ∀ i ∈ coeffSupport D c, v i ≤ y := by
  obtain ⟨i,hi⟩ := coeffSupport_nonempty.mpr hc
  have : Nonempty ↥(coeffSupport D c) := ⟨⟨i,hi⟩⟩
  exact ⟨fun h _ hj => (le_occupiedMax v hj).trans h, fun h => ciSup_le fun j => h j j.prop⟩

theorem shiftedOrder_mem (hD : 0 < D) (i : ℕ) : shiftedOrder D i ∈ Set.Icc (0:ℝ) 1 :=
  nat_div_mem_unit hD (min_le_right _ _)

theorem JetProfile.endpointPrice_le_top (hb : JetProfile b g) (hD : 0 < D) (i : ℕ) :
    endpointPrice b D i ≤ g := by
  have hs := shiftedOrder_mem hD i
  exact (min_le_left _ _).trans ((hb.mono (some 0) hs ⟨zero_le_one,le_rfl⟩ hs.2).trans
    (hb.top _).le)

/-- A centre outside the eligible set has effective length zero.
At the clipped order the price is the top, so both sides are false. -/
theorem JetProfile.shiftedOrder_iff (hb : JetProfile b g) (hy : y < g) (hD : 0 < D)
    (p : P1) (i : ℕ) :
    b p (shiftedOrder D i) ≤ y ↔
      i < if p ∈ hb.eligible hy then allowedLength b y D p else 0 := by
  rw [shiftedOrder,hb.value_grid_iff hy hD (min_le_right _ _)]
  by_cases hp : p ∈ hb.eligible hy
  · have := hb.length_lt hy hD hp
    rw [ite_eq_left hp, and_iff_right hp]
    omega
  simp [hp]

theorem JetProfile.endpointPrice_iff (hb : JetProfile b g) (hy : y < g) (hD : 0 < D)
    (i : ℕ) :
    endpointPrice b D i ≤ y ↔
      (i < if some 0 ∈ hb.eligible hy then allowedLength b y D (some 0) else 0) ∨
      (D-i < if none ∈ hb.eligible hy then allowedLength b y D none else 0) := by
  rw [endpointPrice,min_le_iff,hb.shiftedOrder_iff hy hD,hb.shiftedOrder_iff hy hD]

end SpechtRankExponents
