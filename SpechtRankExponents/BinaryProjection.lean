module

public import SpechtRankExponents.BinaryDefs
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! An equivariant retraction from the space of binary words. -/
@[expose] public section
noncomputable section
open Finset SpechtRankSeparation Module
open scoped Classical

namespace SpechtRankExponents.Binary

abbrev Word (N : ℕ) := Fin N → Fin 2

variable {N t : ℕ}

def bits (w : Word N) := univ.filter fun i => w i = 1

def encode (N t : ℕ) : Harmonic N t →ₗ[ℂ] (Word N → ℂ) where
  toFun x w := x.val (bits w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem encode_injective (N t : ℕ) : Function.Injective (encode N t) := by
  intro x y h
  refine Subtype.ext ?_
  funext s
  let w : Word N := fun i => if i ∈ s then 1 else 0
  have hw : bits w = s := by ext i; simp [bits, w]
  rw [← hw]
  exact congrFun h w

def rewire (σ : Orbit.Group N) : (Word N → ℂ) →ₗ[ℂ] (Word N → ℂ) where
  toFun f w := f (fun i => w (σ.symm i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rewire_encode (σ : Orbit.Group N) (x : Harmonic N t) :
    rewire σ (encode N t x) = encode N t (Orbit.action σ x) := by
  funext w
  change x.val (bits (fun i => w (σ.symm i))) = x.val ((bits w).map σ.toEmbedding)
  apply congrArg x.val
  ext i
  simp [bits,mem_map_equiv]

theorem action_comp (σ τ : Orbit.Group N) (x : Harmonic N t) :
    Orbit.action σ (Orbit.action τ x) = Orbit.action (τ*σ) x := by
  refine Subtype.ext ?_
  funext s
  change x.val ((s.map σ.toEmbedding).map τ.toEmbedding) = x.val (s.map (τ*σ).toEmbedding)
  rw [map_map]
  rfl

def project (N t : ℕ) : (Word N → ℂ) →ₗ[ℂ] Harmonic N t where
  toFun f := (Fintype.card (Orbit.Group N) : ℂ)⁻¹ •
    ∑ σ : Orbit.Group N, Orbit.action σ.symm ((encode N t).leftInverse (rewire σ f))
  map_add' f g := by simp only [map_add, sum_add_distrib, smul_add]
  map_smul' a f := by
    simp only [RingHom.id_apply, map_smul, ← smul_sum]
    exact smul_comm _ _ _

theorem project_encode (x : Harmonic N t) : project N t (encode N t x) = x := by
  have hn : (Fintype.card (Orbit.Group N) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [project, LinearMap.coe_mk, AddHom.coe_mk, rewire_encode,
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (encode_injective N t))]
  have h (σ : Orbit.Group N) : Orbit.action σ.symm (Orbit.action σ x) = x :=
    (Orbit.action σ).symm_apply_apply x
  simp only [h,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ hn _

theorem project_rewire (τ : Orbit.Group N) (f : Word N → ℂ) :
    project N t (rewire τ f) = Orbit.action τ (project N t f) := by
  simp only [project, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ ?_
  intro σ
  rw [action_comp]
  have h : (Equiv.mulLeft τ σ).symm * τ = σ.symm := by
    change (τ * σ)⁻¹ * τ = σ⁻¹
    simp [mul_assoc]
  rw [h]
  rfl

end SpechtRankExponents.Binary
