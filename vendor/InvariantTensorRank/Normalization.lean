module

public import InvariantTensorRank.Rees
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section

/-! Finite normalization in characteristic zero and the uniform loss for Rees algebras. -/

noncomputable section
namespace InvariantTensorRank

open scoped nonZeroDivisors
open Module

/-- A finite torsion-free extension of a normal Noetherian domain has
finite normalization when the fraction field extension is separable. -/
theorem finite_over_normal (A R L : Type*) [CommRing A] [IsDomain A] [CharZero A]
    [IsNoetherianRing A] [IsIntegrallyClosed A]
    [CommRing R] [IsDomain R] [Algebra A R] [IsTorsionFree A R] [Module.Finite A R]
    [Field L] [Algebra R L] [IsFractionRing R L] [Algebra A L] [IsScalarTower A R L] :
    Module.Finite R (integralClosure R L) := by
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr (by
    rw [IsScalarTower.algebraMap_eq A R L]
    exact (IsFractionRing.injective R L).comp (FaithfulSMul.algebraMap_injective A R))
  let := FractionRing.liftAlgebra A L
  have := FractionRing.isScalarTower_liftAlgebra A L
  have : FiniteDimensional (FractionRing A) L := by
    obtain ⟨_, s, hs⟩ := Module.Finite.exists_fin (R := A) (M := R)
    exact Module.finite_def.mpr <|
      (span_eq_top_localization_localization (FractionRing A) A⁰ L hs) ▸
        Submodule.fg_span (Set.toFinite _)
  have : CharZero (FractionRing A) := charZero_of_injective_algebraMap
    (IsFractionRing.injective A _)
  have : IsNoetherian A (integralClosure A L) :=
    IsIntegralClosure.isNoetherian A (FractionRing A) L (integralClosure A L)
  let := ((algebraMap R (integralClosure R L)).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R (integralClosure R L) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine @Module.Finite.of_restrictScalars_finite A R (integralClosure R L) _ _ _ _ _ _ _ ?_
  let j : (integralClosure R L) →ₗ[A] (integralClosure A L) :=
    { toFun := fun x => ⟨x.val, isIntegral_trans (A := R) x.val x.property⟩
      map_add' := by intros; rfl
      map_smul' := by
        intro a x
        apply Subtype.ext
        rw [Algebra.smul_def]
        change ((algebraMap R L (algebraMap A R a)) * x.val) = a • x.val
        rw [← IsScalarTower.algebraMap_apply, Algebra.smul_def] }
  exact Module.Finite.of_injective j fun x y h => Subtype.ext (congrArg (fun p : integralClosure A L => p.val) h)

/-- Noether normalization reduces the affine case to a polynomial ring. -/
theorem affine_normalization (K R L : Type*) [Field K] [CharZero K] [CommRing R] [IsDomain R]
    [Algebra K R] [Algebra.FiniteType K R]
    [Field L] [Algebra R L] [IsFractionRing R L] :
    Module.Finite R (integralClosure R L) := by
  obtain ⟨n, g, hg, hfinite⟩ := exists_finite_inj_algHom_of_fg K R
  let A := MvPolynomial (Fin n) K
  let : Algebra A R := g.toRingHom.toAlgebra
  let : Algebra A L := ((algebraMap R L).comp g.toRingHom).toAlgebra
  have : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite A R := hfinite
  have : IsTorsionFree A R := Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  exact finite_over_normal A R L

open Polynomial

/-- A common denominator clears both numerator and denominator in the Rees ring. -/
theorem rees_fraction {R : Type*} [CommRing R] [IsDomain R] (I : Ideal R) (hne : I ≠ ⊥) :
    IsFractionRing (reesAlgebra I) (FractionRing (Polynomial R)) := by
  let L := FractionRing (Polynomial R)
  let φ := algebraMap (Polynomial R) L
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  apply IsFractionRing.of_field
  intro z
  obtain ⟨p, b, _, rfl⟩ := IsFractionRing.div_surjective (Polynomial R) z
  let N := max p.natDegree b.natDegree
  have clear (u : Polynomial R) (hu : u.natDegree ≤ N) :
      C (a^N) * u ∈ reesAlgebra I := by
    rw [mem_reesAlgebra_iff]
    intro i
    rw [coeff_C_mul]
    by_cases hi : i ≤ N
    · exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hi (Ideal.pow_mem_pow ha _))
    rw [coeff_eq_zero_of_natDegree_lt (hu.trans_lt (lt_of_not_ge hi)), mul_zero]
    exact zero_mem _
  refine ⟨⟨_, clear p (le_max_left ..)⟩, ⟨_, clear b (le_max_right ..)⟩, ?_⟩
  change φ p / φ b = φ (C (a^N) * p) / φ (C (a^N) * b)
  rw [map_mul, map_mul]
  exact (mul_div_mul_left _ _ ((map_ne_zero_iff φ
    (IsFractionRing.injective _ _)).mpr (C_ne_zero.mpr (pow_ne_zero _ ha0)))).symm

theorem rees_normalization {K σ : Type*} [Field K] [CharZero K] [Finite σ]
    (I : Ideal (MvPolynomial σ K)) (hne : I ≠ ⊥) :
    Module.Finite (reesAlgebra I) (integralClosure (reesAlgebra I)
      (Polynomial (MvPolynomial σ K))) := by
  let B := MvPolynomial σ K
  let R := ↥(reesAlgebra I)
  let S := Polynomial B
  let L := FractionRing S
  have : IsFractionRing R L := rees_fraction I hne
  have : Algebra.FiniteType K R :=
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have : Module.Finite R (integralClosure R L) := affine_normalization K R L
  have : IsNoetherian R (integralClosure R L) := isNoetherian_of_isNoetherianRing_of_finite R (integralClosure R L)
  let f := IsScalarTower.toAlgHom R S L
  let j : (integralClosure R S) →ₗ[R] (integralClosure R L) :=
    { toFun := fun x => ⟨f x.val, IsIntegral.map f x.property⟩
      map_add' := by intros; exact Subtype.ext (map_add f _ _)
      map_smul' := by intros; exact Subtype.ext (map_smul f _ _) }
  exact Module.Finite.of_injective j fun x y h =>
    Subtype.ext (IsFractionRing.injective S L (congrArg (fun p : integralClosure R L => p.val) h))

end InvariantTensorRank
