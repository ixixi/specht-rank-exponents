module

public import SpechtRankExponents.FiniteCriterion
public import SpechtRankExponents.MinimalBound

/-! A finite family of offending coefficients chosen before testing any valuation. -/
@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace SpechtRankExponents.MatrixTest

variable {V : Type} [AddCommGroup V] [Module ℂ V] {d D k m : ℕ} {g : ℂ[X]}

theorem local_nonzero {B : Fin (d+1) → V} (hB : LinearIndependent ℂ B)
    (p : P1) {i : ℕ} (hi : i ≤ d) : ∑ j, localRow d p i j • B j ≠ 0 := by
  intro he
  have hz := hB.fintypeLinearCombination_injective
    (a₁ := localRow d p i) (a₂ := 0) (by rw [map_zero]; exact he)
  cases p with
  | none =>
    have hr := congrFun hz ⟨d-i,by omega⟩
    simp [localRow,jet,Nat.add_sub_of_le hi] at hr
  | some z =>
    have hr : (taylor z (X^i)).coeff i = 0 := congrFun hz ⟨i,by omega⟩
    have hn : (taylor z (X^i)).coeff i = 1 := by
      simpa only [natDegree_X_pow,leadingCoeff_X_pow] using
        (coeff_taylor_natDegree (r := z) (f := (X:ℂ[X])^i))
    exact one_ne_zero (hn.symm.trans hr)

theorem local_index (hk : k ≤ D) (hg : g.natDegree ≤ k) (p : P1)
    {i : ℕ} (hi : i*D < d*ordAt k g p) : i ≤ d := by
  have h : ordAt k g p ≤ k := by
    cases p with
    | none => exact Nat.sub_le _ _
    | some z =>
      change g.rootMultiplicity z ≤ _
      rw [← count_roots]
      exact (Multiset.count_le_card _ _).trans (card_roots' _ |>.trans hg)
  by_contra! hlt
  exact hi.not_ge (Nat.mul_le_mul hlt.le (h.trans hk))

/-- The second branch uses the short list only when some coefficient
exceeds the price threshold. -/
theorem select_rows {H : ℕ} (hH : 0 < H) (hr : m*d ≤ D) (P : P1 → ℕ → Prop)
    (hP : ∃ p, ∃ i ≤ d, ¬ P p i) (s : Finset (ℕ × ℂ[X])) (hcard : s.card ≤ H)
    (hs : ∀ x ∈ s, x.2.natDegree ≤ x.1 ∧ x.1 ≤ m*d)
    (hbad : ∀ x ∈ s, ∃ p i, i*D < d*ordAt x.1 x.2 p ∧ ¬ P p i) :
    ∃ T : Finset (P1 × ℕ), T.Nonempty ∧ T.card ≤ H ∧
      (∀ a ∈ T, a.2 ≤ d ∧ ¬ P a.1 a.2) ∧
      ∀ x ∈ s, ∃ a ∈ T, a.2 * D < d*ordAt x.1 x.2 a.1 := by
  by_cases hn : s.Nonempty
  · choose p i hi hp using fun x : s => hbad x x.property
    let a (x : s) := (p x,i x)
    refine ⟨univ.image a,?_,card_image_le.trans (by simpa using hcard),?_,?_⟩
    · obtain ⟨x,hx⟩ := hn
      exact ⟨_,mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩⟩
    · intro b hb
      obtain ⟨x,_,rfl⟩ := mem_image.mp hb
      obtain ⟨hg,hk⟩ := hs x x.property
      exact ⟨local_index (hk.trans hr) hg _ (hi x),hp x⟩
    · intro x hx
      exact ⟨_,mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩,hi ⟨x,hx⟩⟩
  · obtain ⟨p,i,hi,hpi⟩ := hP
    exact ⟨{(p,i)},singleton_nonempty _,by rw [card_singleton]; exact hH,
      by simpa using And.intro hi hpi,fun x hx => (hn ⟨x,hx⟩).elim⟩

end SpechtRankExponents.MatrixTest
