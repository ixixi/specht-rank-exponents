module

public import SpechtRankExponents.IndependentEntries
public import SpechtRankExponents.TruncProfile
public import SpechtRankExponents.AlgebraicRank
public import Mathlib.RingTheory.PowerBasis

/-! Truncated geometric lists and the transfer of a finite cost identity to ranks. -/
@[expose] public section
noncomputable section
open Finset Filter Real Polynomial SpechtRankSeparation InvariantTensorRank.Tensor
open scoped Classical

namespace SpechtRankExponents.Net
open Block Binary

variable {D J : ℕ} {c : ℕ → ℂ} {z : ℂ}

def geometricList (z : ℂ) (J i : ℕ) : ℂ := if i ≤ J then z^i else 0

theorem independent_powers (hz : Transcendental ℚ z ∨ J < (minpoly ℚ z).natDegree) :
    LinearIndependent ℚ (fun i : Fin (J+1) => z^(i : ℕ)) := by
  rcases hz with ht | ha
  · refine Fintype.linearIndependent_iff.mpr fun g h i => ?_
    simp_rw [Algebra.smul_def, ← aeval_monomial, ← map_sum] at h
    have he := transcendental_iff.mp ht _ h
    apply_fun lcoeff ℚ i at he
    simp_rw [map_sum,lcoeff_apply,coeff_monomial,Fin.val_eq_val,Finset.sum_ite_eq'] at he
    simpa using he
  exact (linearIndependent_pow (K := ℚ) z).comp
    (fun i : Fin (J+1) => ⟨i, by omega⟩) (by
      intro i j h
      have he := congrArg (Fin.val (n := (minpoly ℚ z).natDegree)) h
      exact Fin.ext he)

theorem geometric_support (hj : J ≤ D)
    (hz : Transcendental ℚ z ∨ J < (minpoly ℚ z).natDegree) :
    coeffSupport D (geometricList z J) = range (J+1) := by
  ext i
  rw [mem_coeffSupport,mem_range,Nat.lt_succ_iff]
  by_cases hi : i ≤ J
  · have hn : z^i ≠ 0 := (independent_powers hz).ne_zero ⟨i,Nat.lt_succ_of_le hi⟩
    simp [geometricList,hi,hn,hi.trans hj]
  simp [geometricList,hi]

theorem geometric_independent (hj : J ≤ D)
    (hz : Transcendental ℚ z ∨ J < (minpoly ℚ z).natDegree) :
    independentEntries D (geometricList z J) := by
  have hi (i : ↥(coeffSupport D (geometricList z J))) : i.val ≤ J :=
    Nat.lt_succ_iff.mp (mem_range.mp (geometric_support hj hz ▸ i.property))
  let e : ↥(coeffSupport D (geometricList z J)) → Fin (J+1) :=
    fun i => ⟨i,Nat.lt_succ_of_le (hi i)⟩
  have h := (independent_powers hz).comp e
    (fun _ _ h => Subtype.ext (congrArg Fin.val h))
  unfold independentEntries
  convert h using 1
  funext i
  exact ite_eq_left (hi i)

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {Φ : Ω → Point} {α ε : ℝ} {N t : ℕ → ℕ}

def independentIdentity (Φ : Ω → Point) (α : ℝ) (D : ℕ) (c : ℕ → ℂ) : Prop :=
  (⨆ x, jetCost (envelope (Φ x) α) D c) =
    occupiedMax D c (fun i => ⨆ x, jetCost (envelope (Φ x) α) D (central i))

theorem independent_prefix [Nonempty Ω] (hc : Pointwise Φ) (ha : 0 < α)
    (ha' : α ≤ 1/3) (hD : 0 < D) (hj : J ≤ D)
    (hs : coeffSupport D c = range (J+1)) (he : independentIdentity Φ α D c) :
    (⨆ x, jetCost (envelope (Φ x) α) D c) =
      ⨆ x, envelope (Φ x) α (some 0) ((min (J+1) D : ℕ) / (D : ℝ)) := by
  have hn := coeffSupport_nonempty.mp (hs.symm ▸ nonempty_range_iff.mpr (by omega))
  rw [← joint_cost_prefix_exact hc ha ha' hD hj]
  unfold independentIdentity at he
  rw [he]
  refine eq_of_forall_ge_iff fun y => ?_
  rw [occupiedMax_le_iff hn,prefixMax_le_iff,hs]
  simp

theorem independent_transfer (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t n / 2, c i ≠ 0) →
      independentIdentity Φ α (t n / 2) c →
      ∀ r : (ℕ → ℂ) → ℝ, (∀ d, (∃ i ≤ t n/2, d i ≠ 0) →
        asymptoticRank (harmonicArray (N n) (t n) (t n/2) d) ≤ r d ∧
          r d ≤ rank (harmonicArray (N n) (t n) (t n/2) d)) →
      |logb 2 (r c) / N n -
        occupiedMax (t n/2) c (fun i => logb 2 (r (central i)) / N n)| < ε := by
  filter_upwards [variational hc hd h (show 0 < ε / 3 by positivity)] with n hn c hne he r hr
  let E := fun d => ⨆ x, jetCost (envelope (Φ x) α) (t n/2) d
  let R := fun d => logb 2 (r d) / N n
  have H (d : ℕ → ℂ) (hd : ∃ i ≤ t n / 2, d i ≠ 0) : |R d - E d| < ε/3 :=
    hn d hd _ (hr d hd).1 (hr d hd).2
  let M := occupiedMax (t n/2) c (fun i => R (central i))
  have hi (i : ℕ) (hi : i ∈ coeffSupport (t n/2) c) :
      |R (central i) - E (central i)| < ε/3 :=
    H _ ⟨i,(mem_coeffSupport.mp hi).1,by simp [central]⟩
  have h1 : E c ≤ M + ε/3 := by
    unfold independentIdentity at he
    unfold E
    rw [he,occupiedMax_le_iff hne]
    intro i hmem
    have hl : R (central i) ≤ M := le_occupiedMax (fun j => R (central j)) hmem
    change E (central i) ≤ _
    linarith [(abs_lt.mp (hi i hmem)).1]
  have h2 : M ≤ E c + ε/3 := by
    apply (occupiedMax_le_iff hne).mpr
    intro i hmem
    have hl : E (central i) ≤ E c := (le_occupiedMax (fun j => E (central j)) hmem).trans_eq he.symm
    linarith [(abs_lt.mp (hi i hmem)).2]
  change |R c - M| < ε
  rw [abs_lt]
  constructor <;> linarith [(abs_lt.mp (H c hne)).1,(abs_lt.mp (H c hne)).2]

end SpechtRankExponents.Net
