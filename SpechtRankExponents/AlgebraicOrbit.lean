module

public import SpechtRankExponents.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Cardinality

/-! Moving transcendental centres off a finite set, fixing all algebraic numbers. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace SpechtRankExponents

abbrev AlgNumbers := ↥(algebraicClosure ℚ ℂ)
abbrev AlgAut := ℂ ≃ₐ[AlgNumbers] ℂ

/-- A projective point with coordinates in the algebraic closure of the rationals. -/
def IsAlgPoint : P1 → Prop
  | none => True
  | some z => IsAlgebraic ℚ z

def conjPoint (σ : AlgAut) (p : P1) : P1 := p.map σ

theorem conjPoint_fixed (σ : AlgAut) {p : P1} (hp : IsAlgPoint p) :
    conjPoint σ p = p := by
  cases p with
  | none => rfl
  | some z =>
    have h : σ z = z := σ.commutes (⟨z,mem_algebraicClosure_iff.mpr hp⟩ : AlgNumbers)
    simp [conjPoint,h]

theorem conjPoint_symm (σ : AlgAut) (p : P1) : conjPoint σ.symm (conjPoint σ p) = p := by
  cases p <;> simp [conjPoint]

theorem conjPoint_trans (σ τ : AlgAut) (p : P1) :
    conjPoint (σ.trans τ) p = conjPoint τ (conjPoint σ p) := by
  cases p <;> rfl

theorem conjPoint_isAlg_iff (σ : AlgAut) (p : P1) : IsAlgPoint (conjPoint σ p) ↔ IsAlgPoint p := by
  refine ⟨fun h => ?_, fun h => (conjPoint_fixed σ h).symm ▸ h⟩
  have h' := (conjPoint_symm σ p).symm.trans (conjPoint_fixed σ.symm h)
  exact h'.symm ▸ h

/-- Extend a permutation of a transcendence basis while fixing its base field. -/
theorem exists_algAut_permute {ι : Type} {v : ι → ℂ}
    (hv : IsTranscendenceBasis AlgNumbers v) (e : Equiv.Perm ι) :
    ∃ σ : AlgAut, ∀ i, σ (v i) = v (e i) := by
  let A := Algebra.adjoin AlgNumbers (Set.range v)
  let _ : IsAlgClosure A ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let a := hv.1.aevalEquiv
  let τ : A ≃ₐ[AlgNumbers] A :=
    (a.symm.trans (MvPolynomial.renameEquiv AlgNumbers e)).trans a
  let σ := IsAlgClosure.equivOfEquiv ℂ ℂ τ.toRingEquiv
  have he (x : A) : σ (algebraMap A ℂ x) = algebraMap A ℂ (τ x) :=
    IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ τ.toRingEquiv x
  have hfix (x : AlgNumbers) : σ (algebraMap AlgNumbers ℂ x) = algebraMap AlgNumbers ℂ x := by
    rw [IsScalarTower.algebraMap_apply AlgNumbers A ℂ x, he, τ.commutes]
  refine ⟨AlgEquiv.ofRingEquiv hfix, ?_⟩
  have hx (i : ι) : algebraMap A ℂ (a (MvPolynomial.X i)) = v i :=
    (hv.1.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _)
  intro i
  change σ (v i) = v (e i)
  rw [← hx i, he, ← hx (e i)]
  simp only [τ, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]

open Cardinal in
theorem complex_basis_infinite {B : Set ℂ}
    (hB : IsTranscendenceBasis AlgNumbers (Subtype.val : B → ℂ)) : B.Infinite := by
  intro h
  have hK : Cardinal.mk AlgNumbers ≤ ℵ₀ :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgNumbers).trans
      (max_le mk_le_aleph0 le_rfl)
  have hc := IsAlgClosed.cardinal_le_max_transcendence_basis' _ hB
  rw [mk_complex] at hc
  exact aleph0_lt_continuum.not_ge (hc.trans (max_le (max_le hK h.lt_aleph0.le) le_rfl))

theorem exists_conjPoint_avoid_one {p : P1} (hp : ¬IsAlgPoint p) (T : Finset P1) :
    ∃ σ : AlgAut, conjPoint σ p ∉ T := by
  cases p with
  | none => exact (hp trivial).elim
  | some z =>
    have hz : Transcendental ℚ z := hp
    have hs : AlgebraicIndepOn AlgNumbers id ({z} : Set ℂ) :=
      (algebraicIndependent_singleton_iff (⟨z,rfl⟩ : ({z} : Set ℂ))).mpr hz.algebraicClosure
    obtain ⟨B,hsub,hB⟩ := exists_isTranscendenceBasis_superset hs
    obtain ⟨w,hw,hT⟩ := (complex_basis_infinite hB).exists_notMem_finset (T.image (·.getD 0))
    let i : B := ⟨z,hsub rfl⟩
    let j : B := ⟨w,hw⟩
    obtain ⟨σ,hσ⟩ := exists_algAut_permute hB (Equiv.swap i j)
    have h : σ z = w := by simpa only [Equiv.swap_apply_left] using hσ i
    refine ⟨σ, fun hmem => hT ?_⟩
    exact mem_image.mpr ⟨conjPoint σ (some z), hmem, h⟩

/-- Avoid finitely many targets simultaneously. To add a source point, fix a
postcomposition for each of its possible bad images. First make the old
source points miss the targets and all their indicated preimages. -/
theorem exists_conjPoint_avoid (S T : Finset P1) :
    ∃ σ : AlgAut, ∀ p ∈ S, ¬ IsAlgPoint p → conjPoint σ p ∉ T := by
  induction S using Finset.induction_on generalizing T with
  | empty => exact ⟨AlgEquiv.refl,by simp⟩
  | @insert p S hp ih =>
    have hτ (q : P1) : ∃ τ : AlgAut, ¬ IsAlgPoint q → conjPoint τ q ∉ T := by
      by_cases h : IsAlgPoint q
      · exact ⟨AlgEquiv.refl,fun hn => (hn h).elim⟩
      obtain ⟨τ,hτ⟩ := exists_conjPoint_avoid_one h T
      exact ⟨τ, fun _ => hτ⟩
    choose τ hτ using hτ
    let U := T.biUnion fun q => T.image (conjPoint (τ q).symm)
    obtain ⟨σ,hσ⟩ := ih (T ∪ U)
    by_cases hm : conjPoint σ p ∈ T
    · let q := conjPoint σ p
      refine ⟨σ.trans (τ q), ?_⟩
      intro x hx hn
      rw [conjPoint_trans]
      rcases mem_insert.mp hx with rfl | h
      · exact hτ q (mt (conjPoint_isAlg_iff σ _).mp hn)
      intro hb
      exact hσ x h hn (mem_union_right _ (mem_biUnion.mpr
        ⟨q, hm, mem_image.mpr ⟨_,hb,conjPoint_symm (τ q) _⟩⟩))
    · refine ⟨σ, ?_⟩
      intro x hx hn
      rcases mem_insert.mp hx with rfl | h
      · exact hm
      · exact fun hb => hσ x h hn (mem_union_left _ hb)

end SpechtRankExponents
