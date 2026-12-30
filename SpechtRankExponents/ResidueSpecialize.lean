module

public import SpechtRankExponents.ValJets
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Jacobson.Ring

/-! Finite specialization to the complex numbers. A linear extension outside
the integral algebra lets us extract the leading Taylor coefficients without
choosing a complementary space of binary forms. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents.Residue

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] [Algebra ℂ K]

structure Specialization (v : Valuation K Γ) (s : Finset K) where
  A : Subalgebra ℂ K
  L : K →ₗ[ℂ] ℂ
  mem : ∀ x ∈ s, x ∈ A
  one : L 1 = 1
  mul : ∀ x ∈ A, ∀ y ∈ A, L (x*y) = L x * L y
  small : ∀ x ∈ A, v x < 1 → L x = 0
  unit : ∀ x ∈ s, v x = 1 → L x ≠ 0

/-- Take a closed point above the ideal of strictly small elements. -/
theorem closed_point (v : Valuation K Γ) (A : Subalgebra ℂ K) [Algebra.FiniteType ℂ A]
    (ha : ∀ x ∈ A, v x ≤ 1) :
    ∃ φ : A →ₐ[ℂ] ℂ, ∀ x : A, v (x : K) < 1 → φ x = 0 := by
  let I : Ideal A := {
    carrier := {x | v (x : K) < 1}
    zero_mem' := by simp
    add_mem' := fun hx hy => v.map_add_lt hx hy
    smul_mem' := fun x y hy => by
      change v ((x : K) * (y : K)) < 1
      rw [map_mul]
      exact ((mul_le_mul_of_nonneg_right (ha _ x.property) zero_le).trans_eq
        (one_mul _)).trans_lt hy
  }
  have hn : I ≠ ⊤ := (Ideal.ne_top_iff_one I).mpr (by change ¬ v (1 : K) < 1; simp)
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal I hn
  let : Field (A ⧸ M) := Ideal.Quotient.field M
  have : Module.Finite ℂ (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℂ _
  let ψ : (A ⧸ M) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ ℂ M), fun x hx => ?_⟩
  change ψ (Ideal.Quotient.mk M x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle (show x ∈ I from hx)), map_zero]

theorem exists_specialization (v : Valuation K Γ) (hc : ∀ a : ℂ, v (algebraMap ℂ K a) ≤ 1)
    (s : Finset K) (hs : ∀ x ∈ s, v x ≤ 1) : Nonempty (Specialization v s) := by
  let t := s ∪ (s.filter (fun x => v x = 1)).image (fun x => x⁻¹)
  have ht : ∀ x ∈ t, v x ≤ 1 := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact hs x h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      rw [map_inv₀, (mem_filter.mp hy).2, inv_one]
  let A := Algebra.adjoin ℂ (t : Set K)
  have ha (x : K) (hx : x ∈ A) : v x ≤ 1 := by
    refine Algebra.adjoin_induction (p := fun x _ => v x ≤ 1)
      (fun x h => ht x h) hc (fun _ _ _ _ hx hy => v.map_add_le hx hy) ?_ hx
    intro a b _ _ h₁ h₂
    rw [map_mul]
    exact (mul_le_mul_of_nonneg h₁ h₂ zero_le zero_le).trans_eq (one_mul _)
  obtain ⟨φ,hφ⟩ := closed_point v A ha
  obtain ⟨L,hL⟩ := LinearMap.exists_extend (p := A.toSubmodule) φ.toLinearMap
  have he (x : A) : L (x : K) = φ x := LinearMap.ext_iff.mp hL x
  have h1 : L (1 : K) = 1 := (he 1).trans (map_one φ)
  have hm (x : K) (hx : x ∈ A) (y : K) (hy : y ∈ A) : L (x*y) = L x * L y := by
    exact (he (⟨x,hx⟩ * ⟨y,hy⟩)).trans ((map_mul φ _ _).trans
      (congrArg₂ (· * ·) (he ⟨x,hx⟩).symm (he ⟨y,hy⟩).symm))
  have hmem (x : K) (hx : x ∈ s) : x ∈ A :=
    Algebra.subset_adjoin (show x ∈ t from mem_union_left _ hx)
  refine ⟨A,L,hmem,h1,hm,fun x hx h => (he ⟨x,hx⟩).trans (hφ _ h), ?_⟩
  intro x hx hv hx'
  have hx0 : x ≠ 0 := v.ne_zero_iff.mp (hv ▸ one_ne_zero : v x ≠ 0)
  have hinv : x⁻¹ ∈ A := Algebra.subset_adjoin (show x⁻¹ ∈ t from mem_union_right _
    (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hv⟩,rfl⟩))
  have hu := hm x (hmem x hx) _ hinv
  rw [mul_inv_cancel₀ hx0, h1, hx', zero_mul] at hu
  exact one_ne_zero hu

end SpechtRankExponents.Residue
