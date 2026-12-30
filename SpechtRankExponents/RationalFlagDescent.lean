module

public import SpechtRankExponents.AlgebraicOrbit
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! Descent by eliminating coordinates. Neither a choice of echelon form nor a
topological assumption on the field automorphisms is needed. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace SpechtRankExponents.Net

/-- Extend an automorphism of the algebraic numbers over a transcendence
basis and then to the algebraic closure. -/
theorem extend_algNumbers (τ : AlgNumbers ≃ₐ[ℚ] AlgNumbers) :
    ∃ σ : ℂ ≃+* ℂ, ∀ z : AlgNumbers, σ z = τ z := by
  obtain ⟨B,hB⟩ := exists_isTranscendenceBasis AlgNumbers ℂ
  let v : B → ℂ := Subtype.val
  let A := Algebra.adjoin AlgNumbers (Set.range v)
  let _ : IsAlgClosure A ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hB
  let a := hB.1.aevalEquiv
  let e : A ≃+* A :=
    (a.toRingEquiv.symm.trans (MvPolynomial.mapEquiv B τ.toRingEquiv)).trans a.toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e,fun z => ?_⟩
  have he (x : AlgNumbers) : algebraMap A ℂ (a (MvPolynomial.C x)) = (x : ℂ) :=
    (hB.1.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_C v x)
  rw [← he z, IsAlgClosure.equivOfEquiv_algebraMap,← he (τ z)]
  have h : e (a (MvPolynomial.C z)) = a (MvPolynomial.C (τ z)) := by
    change a (MvPolynomial.mapEquiv B τ.toRingEquiv (a.symm (a (MvPolynomial.C z)))) = _
    rw [AlgEquiv.symm_apply_apply,MvPolynomial.mapEquiv_apply,MvPolynomial.map_C]
    rfl
  rw [h]

theorem rational_of_fixed {z : ℂ} (hz : ∀ σ : ℂ ≃+* ℂ, σ z = z) :
    ∃ q : ℚ, z = q := by
  have halg : IsAlgebraic ℚ z := by
    by_contra h
    obtain ⟨σ,hσ⟩ := exists_conjPoint_avoid_one (p := some z) h {some z}
    exact hσ (mem_singleton.mpr (congrArg some (hz σ.toRingEquiv)))
  let a : AlgNumbers := ⟨z,mem_algebraicClosure_iff.mpr halg⟩
  have ha : ∀ τ : AlgNumbers ≃ₐ[ℚ] AlgNumbers, τ a = a := by
    intro τ
    obtain ⟨σ,hσ⟩ := extend_algNumbers τ
    exact Subtype.ext ((hσ a).symm.trans (hz σ))
  obtain ⟨q,hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) a).mpr ha
  have he := congrArg (algebraMap AlgNumbers ℂ) hq
  rw [← IsScalarTower.algebraMap_apply ℚ AlgNumbers ℂ] at he
  exact ⟨q,he.symm⟩

/-- If a normalized vector has a movable entry, subtracting its conjugate
eliminates the pivot. Eliminate the movable entry from the other summand. -/
theorem rational_span {ι : Type*} [Fintype ι] (U : Submodule ℂ (ι → ℂ))
    (hU : ∀ σ : ℂ ≃+* ℂ, ∀ w ∈ U, σ ∘ w ∈ U) :
    U ≤ Submodule.span ℂ {w | w ∈ U ∧ ∀ j, ∃ q : ℚ, w j = q} := by
  let V := Submodule.span ℂ {w | w ∈ U ∧ ∀ j, ∃ q : ℚ, w j = q}
  suffices ∀ S : Finset ι, ∀ w ∈ U, (∀ j ∉ S, w j = 0) → w ∈ V by
    exact fun w hw => this univ w hw (by simp)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro w hw hS
    by_cases hw' : w = 0
    · exact hw'.symm ▸ V.zero_mem
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hw'
    change w i ≠ 0 at hi
    let u := (w i)⁻¹ • w
    have hu : u ∈ U := U.smul_mem _ hw
    have hi' : u i = 1 := inv_mul_cancel₀ hi
    have hiS : i ∈ S := by_contra fun h => hi (hS i h)
    have huS (j : ι) (hj : j ∉ S) : u j = 0 := by simp [u,hS j hj]
    suffices u ∈ V by simpa [u,smul_smul,hi] using V.smul_mem (w i) this
    by_cases hf : ∀ j, ∀ σ : ℂ ≃+* ℂ, σ (u j) = u j
    · exact Submodule.subset_span ⟨hu,fun j => rational_of_fixed (hf j)⟩
    push Not at hf
    obtain ⟨j,σ,hj⟩ := hf
    have hjS : j ∈ S := by
      by_contra h
      exact hj (by rw [huS j h,map_zero])
    let d := u - σ ∘ u
    have hd : d ∈ U := U.sub_mem hu (hU σ u hu)
    have hdS (k : ι) (hk : k ∉ S) : d k = 0 := by simp [d,huS k hk]
    have hdV : d ∈ V := by
      apply ih _ (erase_ssubset hiS) d hd
      intro k hk
      by_cases he : k = i
      · simp [he,d,hi']
      exact hdS _ fun h => hk (mem_erase.mpr ⟨he,h⟩)
    have hdj : d j ≠ 0 := sub_ne_zero.mpr (Ne.symm hj)
    let a := u j / d j
    have hrV : u - a • d ∈ V := by
      apply ih _ (erase_ssubset hjS) _ (U.sub_mem hu (U.smul_mem a hd))
      intro k hk
      by_cases he : k = j
      · simp [he,a,div_mul_cancel₀ _ hdj]
      have h : k ∉ S := fun h => hk (mem_erase.mpr ⟨he,h⟩)
      simp [huS k h,hdS k h]
    simpa using V.add_mem hrV (V.smul_mem a hdV)

end SpechtRankExponents.Net
