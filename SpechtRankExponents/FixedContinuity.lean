module

public import SpechtRankExponents.ThresholdSlots

/-! Uniform continuity in the fraction parameter and rounding below a root order. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical

namespace SpechtRankExponents

variable {b : P1 → ℝ → ℝ} {g ε : ℝ} {d D i : ℕ}

/-- The modulus is common to all projective centres. Outside a finite set
the range of the whole nondecreasing profile lies inside one ε interval. -/
theorem JetProfile.uniform (hb : JetProfile b g) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p, ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1,
      |s-u| < δ → |b p s - b p u| < ε := by
  have he (p : P1) := (Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hb.contin p))) ε hε
  choose δ hd hu using he
  have hy : g - ε < g := sub_lt_self _ hε
  let S := insert (none : P1) (hb.eligible hy)
  obtain ⟨q,hq,hmin⟩ := S.exists_min_image δ (insert_nonempty _ _)
  refine ⟨δ q,hd q,?_⟩
  intro p s hs u hU hsu
  by_cases hp : p ∈ hb.eligible hy
  · simpa only [Real.dist_eq] using hu p s hs u hU
      (by rw [Real.dist_eq]; exact hsu.trans_le (hmin p (mem_insert_of_mem hp)))
  rw [hb.mem_eligible hy,not_le] at hp
  have bounds (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
      g-ε < b p v ∧ b p v ≤ g :=
    ⟨hp.trans_le (hb.mono p ⟨le_rfl,zero_le_one⟩ hv hv.1),
      (hb.mono p hv ⟨zero_le_one,le_rfl⟩ hv.2).trans_eq (hb.top p)⟩
  obtain ⟨hl,hh⟩ := bounds s hs
  obtain ⟨hl',hh'⟩ := bounds u hU
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- The largest integer strictly below d i / D. -/
def lastBelow (d D i : ℕ) : ℕ := ⌈d * ((i:ℝ) / D)⌉₊ - 1

theorem lastBelow_bounds (hd : 0 < d) (hi : 0 < i) (hiD : i ≤ D) :
    lastBelow d D i < d ∧ lastBelow d D i * D < d * i ∧
      0 < (i:ℝ)/D - (lastBelow d D i:ℝ)/d ∧
      (i:ℝ)/D - (lastBelow d D i:ℝ)/d ≤ 1/(d:ℝ) := by
  have hD := hi.trans_le hiD
  have hd' : (0:ℝ) < d := by positivity
  have hD' : (0:ℝ) < D := by positivity
  let x := d * ((i:ℝ) / D)
  have hx : 0 < x := by unfold x; positivity
  have hc : ⌈x⌉₊ ≤ d := Nat.ceil_le.mpr
    (mul_le_of_le_one_right hd'.le (nat_div_mem_unit hD hiD).2)
  have hp := Nat.ceil_pos.mpr hx
  have he : (lastBelow d D i : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
    rw [lastBelow,Nat.cast_sub (show 1 ≤ ⌈x⌉₊ from hp),Nat.cast_one]
  have hl : (lastBelow d D i : ℝ) < x := by
    rw [he]
    linarith [Nat.ceil_lt_add_one hx.le]
  have hh : x ≤ (lastBelow d D i : ℝ) + 1 := by
    rw [he,sub_add_cancel]
    exact Nat.le_ceil _
  refine ⟨by change ⌈x⌉₊ - 1 < d; omega,?_,?_,?_⟩
  · unfold x at hl
    rw [← mul_div_assoc,lt_div_iff₀ hD'] at hl
    exact_mod_cast hl
  · rw [sub_pos,div_lt_iff₀ hd',mul_comm]
    exact hl
  · rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hd',mul_comm,add_comm]
    exact hh

end SpechtRankExponents
