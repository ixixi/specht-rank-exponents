module

public import SpechtRankExponents.IndependentRank
public import SpechtRankExponents.RationalFlagCost

/-! Full-spectrum consequences for independent entries, including geometric lists. -/
@[expose] public section
noncomputable section
open Finset Filter Real SpechtRankSeparation InvariantTensorRank.Tensor
open scoped Classical

namespace SpechtRankExponents.Net
open Block Binary

variable {Ω : Type*} {Φ : Ω → Point} {D J : ℕ}
  {α ε : ℝ} {c : ℕ → ℂ} {z : ℂ} {N t : ℕ → ℕ}

theorem independent_cost [Nonempty Ω] (hs : ConjugationClosed Φ)
    (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D)
    (hc : independentEntries D c) (hn : ∃ i ≤ D, c i ≠ 0) :
    independentIdentity Φ α D c :=
  independent_cost_of_span ha ha' hD (rational_costSpace hs ha ha' hD) hc hn

theorem classical_independent_cost (hd : Duality classicalSpectrum)
    (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D)
    (hc : independentEntries D c) (hn : ∃ i ≤ D, c i ≠ 0) :
    independentIdentity classicalSpectrum α D c := by
  have := hd.nonempty
  exact independent_cost classicalSpectrum_closed ha ha' hD hc hn

variable [TopologicalSpace Ω] [CompactSpace Ω]

theorem independent_full_support [Nonempty Ω] (hp : Pointwise Φ)
    (hs : ConjugationClosed Φ) (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D)
    (hc : independentEntries D c) (hn : ∀ i ≤ D, c i ≠ 0) :
    (⨆ x, jetCost (envelope (Φ x) α) D c) = ⨆ x, envelope (Φ x) α none 1 := by
  have h : coeffSupport D c = range (D+1) := by
    ext i
    rw [mem_coeffSupport,mem_range,Nat.lt_succ_iff]
    exact ⟨And.left,fun h => ⟨h,hn _ h⟩⟩
  have he := independent_prefix hp ha ha' hD le_rfl h
    (independent_cost hs ha ha' hD hc ⟨0,Nat.zero_le _,hn _ (Nat.zero_le _)⟩)
  rw [min_eq_right (by omega),div_self (by positivity)] at he
  exact he.trans (iSup_congr fun x => (jet_profile (Φ x) ha ha').top _)

theorem geometric_cost [Nonempty Ω] (hp : Pointwise Φ) (hs : ConjugationClosed Φ)
    (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) (hj : J ≤ D)
    (hz : Transcendental ℚ z ∨ J < (minpoly ℚ z).natDegree) :
    (⨆ x, jetCost (envelope (Φ x) α) D (geometricList z J)) =
      ⨆ x, envelope (Φ x) α (some 0) ((min (J+1) D : ℕ) / (D : ℝ)) :=
  independent_prefix hp ha ha' hD hj (geometric_support hj hz)
    (independent_cost hs ha ha' hD (geometric_independent hj hz)
      ⟨0,Nat.zero_le _,by simp [geometricList]⟩)

theorem geometric_ranks (hp : Pointwise Φ) (hd : Duality Φ) (hs : ConjugationClosed Φ)
    (h : Sizes α N t) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ J ≤ t n / 2, ∀ z : ℂ, (Transcendental ℚ z ∨ J < (minpoly ℚ z).natDegree) →
      ∀ r : ℝ, asymptoticRank (harmonicArray (N n) (t n) (t n/2) (geometricList z J)) ≤ r →
        r ≤ rank (harmonicArray (N n) (t n) (t n/2) (geometricList z J)) →
        |logb 2 r / N n -
          ⨆ x, envelope (Φ x) α (some 0) ((min (J+1) (t n/2) : ℕ) / (↑(t n/2 : ℕ) : ℝ))| < ε := by
  have := hd.nonempty
  filter_upwards [h.half_pos,variational hp hd h hε] with n hD hn J hj z hz r hlo hhi
  rw [← geometric_cost hp hs h.pos h.stable hD hj hz]
  exact hn _ ⟨0,Nat.zero_le _,by simp [geometricList]⟩ r hlo hhi

theorem independent_ranks (hp : Pointwise Φ) (hd : Duality Φ) (hs : ConjugationClosed Φ)
    (h : Sizes α N t) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t n / 2, c i ≠ 0) →
      independentEntries (t n / 2) c →
      ∀ r : (ℕ → ℂ) → ℝ, (∀ d, (∃ i ≤ t n/2, d i ≠ 0) →
        asymptoticRank (harmonicArray (N n) (t n) (t n/2) d) ≤ r d ∧
          r d ≤ rank (harmonicArray (N n) (t n) (t n/2) d)) →
      |logb 2 (r c) / N n -
        occupiedMax (t n/2) c (fun i => logb 2 (r (central i)) / N n)| < ε := by
  have := hd.nonempty
  filter_upwards [h.half_pos,independent_transfer hp hd h hε] with n hD hn c hc hi
  exact hn c hc (independent_cost hs h.pos h.stable hD hi hc)

end SpechtRankExponents.Net
