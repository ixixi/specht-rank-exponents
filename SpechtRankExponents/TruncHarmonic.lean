module

public import SpechtRankExponents.TruncTest

/-! Rank and point prices on the entire prefix space. -/
@[expose] public section
noncomputable section
open Finset Filter Real SpechtRankSeparation Module InvariantTensorRank.Tensor
open scoped Classical Topology

namespace SpechtRankExponents
open Block

namespace Binary
variable {N t J : ℕ}

/-- Evaluate a trilinear form on the same basis used for the rank
in the variational formula. -/
def rankOnBasis (w : CForm N t) : ℕ :=
  let B := finBasis ℂ (Harmonic N t)
  rank (fun i : Fin 3 → Fin (finrank ℂ (Harmonic N t)) =>
    w (B (i 0)) (B (i 1)) (B (i 2)))

theorem rankPrefix_eq (N : ℕ) (hj : J ≤ t/2) :
    rankPrefix N t J = (range (J+1)).sup (fun i => rankOnBasis (F N t i)) := by
  refine Finset.sup_congr rfl ?_
  intro i hi
  have he := central_form N ((Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hj)
  exact congrArg rankOnBasis he

def spanRankLogs (N t J : ℕ) : Set ℝ :=
  (fun w => logb 2 (rankOnBasis w) / N) '' {w | w ∈ initialSpan (F N t) J ∧ w ≠ 0}

theorem spanRankLogs_eq (hN : 3*t ≤ N) (hj : J ≤ t/2) :
    spanRankLogs N t J = prefixValues
      (fun c => logb 2 (rank (harmonicArray N t (t/2) c)) / N) (t/2) J :=
  (prefixValues_image hN hj (fun w => logb 2 (rankOnBasis w) / N)).symm

theorem spanRankLogs_max (hN : 3*t ≤ N) (hj : J ≤ t/2) :
    IsGreatest (spanRankLogs N t J) (sSup (spanRankLogs N t J)) := by
  rw [spanRankLogs_eq hN hj]
  exact rank_span_maximum N hj

end Binary

open Binary
variable {Ω : Type*} {b : Ω → P1 → ℝ → ℝ} {g : Ω → ℝ}
  {s : ℝ} {N t j : ℕ → ℕ} {φ : Point}

/-- Both expressions in (17), with an arbitrary convergent ratio
including zero and one. -/
theorem TruncationLaw.rank_limit
    (h : TruncationLaw b g (half t)
      (fun n c => logb 2 (rank (harmonicArray (N n) (t n) (t n/2) c)) / N n))
    (hst : ∀ᶠ n in atTop, 3*t n ≤ N n)
    (hj : ∀ᶠ n in atTop, j n ≤ t n/2) (hs : Tendsto (frac t j) atTop (𝓝 s)) :
    Tendsto (fun n => logb 2 ((range (j n + 1)).sup
      (fun i => rankOnBasis (F (N n) (t n) i)) : ℕ) / N n)
      atTop (𝓝 (prefixGamma b s)) ∧
    Tendsto (fun n => sSup (spanRankLogs (N n) (t n) (j n))) atTop (𝓝 (prefixGamma b s)) := by
  constructor
  · refine (h.prefix_rank_limit hj hs).congr' ?_
    filter_upwards [hj] with n hJ
    rw [rankPrefix_eq _ hJ]
  refine (h.prefix_limits (j := j) hj hs).2.congr' ?_
  filter_upwards [hst,hj] with n hN hJ
  rw [spanRankLogs_eq hN hJ]
  rfl

theorem TruncationLaw.price_limit
    (h : TruncationLaw b g (half t) (fun n c => formLog φ (N n) (t n) c / N n))
    (hst : ∀ᶠ n in atTop, 3*t n ≤ N n)
    (hj : ∀ᶠ n in atTop, j n ≤ t n/2) (hs : Tendsto (frac t j) atTop (𝓝 s)) :
    Tendsto (fun n => headLog φ (N n) (t n) (some 0) (j n) / N n) atTop
      (𝓝 (prefixGamma b s)) ∧
    Tendsto (fun n => sSup ((fun w => logb 2 (φ.price (N n) (t n) w) / N n) ''
      {w | w ∈ initialSpan (F (N n) (t n)) (j n) ∧ w ≠ 0})) atTop (𝓝 (prefixGamma b s)) := by
  obtain ⟨h₁,h₂⟩ := h.prefix_limits (j := j) hj hs
  constructor
  · refine h₁.congr' ?_
    filter_upwards [hst,hj] with n hN hJ
    exact head_prefix φ hN hJ
  refine h₂.congr' ?_
  filter_upwards [hst,hj] with n hN hJ
  exact congrArg sSup (prefixValues_image hN hJ (fun w => logb 2 (φ.price (N n) (t n) w) / N n))

end SpechtRankExponents
