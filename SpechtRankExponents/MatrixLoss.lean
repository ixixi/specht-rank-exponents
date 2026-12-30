module

public import InvariantTensorRank.Products
public import Mathlib.Basic.Complex.Basic

/-! Valuations on the field of fractions suffice for a homogeneous power bound.
The auxiliary variable of the Rees ring is independent of all matrix entries. -/

@[expose] public section
noncomputable section
open InvariantTensorRank
namespace SpechtRankExponents.MatrixTest

variable {B : Type} [CommRing B] [IsDomain B]

/-- The comparison uses multiplicative valuations. In particular, a larger
order of vanishing gives a smaller value. -/
def Dominated (x : B) (S : Set B) : Prop :=
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation (FractionRing B) Γ),
    (∀ y : B, v (algebraMap B (FractionRing B) y) ≤ 1) →
    ∃ y ∈ S, v (algebraMap B (FractionRing B) x) ≤ v (algebraMap B (FractionRing B) y)

/-- Restrict a dominating valuation of the Rees ring to the fraction field
of the coefficient ring. No valuation with nonzero support is required. -/
theorem integral_coordinate {S : Set B} {x : B} (hx : Dominated x S) :
    IsIntegral (reesAlgebra (Ideal.span S)) (Polynomial.monomial 1 x) := by
  let L := FractionRing (Polynomial B)
  let j := algebraMap (Polynomial B) L
  let f := j.comp Polynomial.C
  have hf : Function.Injective f :=
    (IsFractionRing.injective (Polynomial B) L).comp Polynomial.C_injective
  apply (isIntegral_algebraMap_iff (B := L)).mp
  apply integral_of_bounded
  intro W hW
  let v := W.valuation.comap (IsFractionRing.lift (K := FractionRing B) hf)
  have hv (a : B) : v (algebraMap B (FractionRing B) a) = W.valuation (j (Polynomial.C a)) := by
    change W.valuation (IsFractionRing.lift hf _) = _
    rw [IsFractionRing.lift_algebraMap]
    rfl
  obtain ⟨y,hy,hxy⟩ := hx _ v (fun a => (hv a).le.trans
    (hW ⟨_, (reesAlgebra (Ideal.span S)).algebraMap_mem a⟩))
  rw [hv,hv] at hxy
  have hmem : Polynomial.monomial 1 y ∈ reesAlgebra (Ideal.span S) :=
    reesAlgebra.monomial_mem.mpr (by simpa only [pow_one] using
      (show y ∈ Ideal.span S from Ideal.subset_span hy))
  have hbound : W.valuation (j (Polynomial.monomial 1 y)) ≤ 1 := hW ⟨_,hmem⟩
  change W.valuation (j (Polynomial.monomial 1 x)) ≤ 1
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul] at hbound ⊢
  exact (mul_le_mul_of_nonneg_right hxy zero_le).trans hbound

/-- One loss works simultaneously for all words, regardless of their length. -/
theorem homogeneous_loss {σ : Type} [Finite σ] {S : Set (MvPolynomial σ ℂ)} {m : ℕ}
    (hne : Ideal.span S ≠ ⊥) (hs : ∀ y ∈ S, y.IsHomogeneous m) :
    ∃ c : ℕ, ∀ s : ℕ, c ≤ s → ∀ x : Fin s → MvPolynomial σ ℂ,
      (∀ i, (x i).IsHomogeneous m) → (∀ i, Dominated (x i) S) →
      ∏ i, x i ∈ Submodule.span ℂ (products S (s-c) (c*m)) := by
  obtain ⟨c,hc⟩ := uniform_loss _ (rees_normalization _ hne)
  refine ⟨c,fun s hcs x hhom hx => ?_⟩
  have hi : IsIntegral (reesAlgebra (Ideal.span S)) (Polynomial.monomial s (∏ i, x i)) := by
    have h : IsIntegral (reesAlgebra (Ideal.span S))
        (∏ i, Polynomial.monomial 1 (x i)) :=
      IsIntegral.prod _ fun i _ => integral_coordinate (hx i)
    simpa only [← Polynomial.C_mul_X_pow_eq_monomial, Finset.prod_mul_distrib,
      ← map_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] using h
  have hh : (∏ i, x i).IsHomogeneous (s*m) := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ x (fun _ => m) (fun i _ => hhom i)
  have he : s*m - (s-c)*m = c*m := by rw [Nat.sub_mul, Nat.sub_sub_self (Nat.mul_le_mul_right m hcs)]
  simpa only [he] using homogeneous_products hs hh (hc s _ hi)

end SpechtRankExponents.MatrixTest
