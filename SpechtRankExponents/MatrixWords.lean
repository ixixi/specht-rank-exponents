module

public import SpechtRankExponents.MatrixLoss
public import InvariantTensorRank.Words
public import Mathlib.LinearAlgebra.Projection

/-! Word coordinates for tensor powers, with arbitrary finite position sets. -/
@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace SpechtRankExponents.MatrixTest

abbrev Ring (W : Type) := MvPolynomial (W × W) ℂ
abbrev Packet (W L : Type) := (L → W) → ℂ

variable {W L M A : Type} [Fintype W] [Fintype L] [Fintype M] [Fintype A]

/-- Kronecker product of blocks of equal length. -/
def blocks (b : A → Packet W L) : Packet W (A × L) :=
  fun u => ∏ a, b a (fun i => u (a,i))

/-- Concatenation of blocks of possibly different lengths. -/
def cat (x : Packet W L) (y : Packet W M) : Packet W (L ⊕ M) :=
  fun u => x (u ∘ Sum.inl) * y (u ∘ Sum.inr)

def reorder (e : L ≃ M) (x : Packet W L) : Packet W M := fun u => x (u ∘ e)

def pureWord (x : L → W) : Packet W L := Pi.single x 1

def purePower (L : Type) [Fintype L] (y : W → ℂ) : Packet W L :=
  fun u => ∏ i, y (u i)

variable {R : Type} [CommSemiring R]

def test (f : ℂ →+* R) (g : L → W → R) (x : Packet W L) : R :=
  ∑ u, f (x u) * ∏ i, g i (u i)

theorem test_blocks (f : ℂ →+* R) (g : A × L → W → R) (b : A → Packet W L) :
    test f g (blocks b) = ∏ a, test f (fun i => g (a,i)) (b a) := by
  unfold test
  rw [Fintype.prod_sum]
  refine Finset.sum_bij' (fun u _ => (Equiv.curry A L W) u) (fun u _ => (Equiv.curry A L W).symm u) (by simp) (by simp) (by simp) (by simp) ?_
  intro u _
  rw [prod_mul_distrib,blocks,map_prod,Fintype.prod_prod_type]
  rfl

theorem test_cat (f : ℂ →+* R) (g : L ⊕ M → W → R) (x : Packet W L) (y : Packet W M) :
    test f g (cat x y) =
      test f (fun i => g (.inl i)) x * test f (fun i => g (.inr i)) y := by
  unfold test
  rw [sum_mul_sum,← Fintype.sum_prod_type']
  refine Finset.sum_bij' (fun u _ => (Equiv.sumArrowEquivProdArrow L M W) u) (fun u _ => (Equiv.sumArrowEquivProdArrow L M W).symm u) (by simp) (by simp) (by simp) (by simp) ?_
  intro u _
  rw [cat,map_mul,Fintype.prod_sum_type,mul_mul_mul_comm]
  rfl

theorem test_reorder (f : ℂ →+* R) (g : M → W → R) (e : L ≃ M) (x : Packet W L) :
    test f g (reorder e x) = test f (g ∘ e) x := by
  apply Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl W))
  intro u
  exact congrArg (f (x (u ∘ e)) * ·) (e.prod_comp (fun i => g i (u i))).symm

theorem test_pureWord (f : ℂ →+* R) (g : L → W → R) (x : L → W) :
    test f g (pureWord x) = ∏ i, g i (x i) := by
  simp [test,pureWord,Pi.single_apply,ite_mul]

theorem test_purePower (f : ℂ →+* R) (g : L → W → R) (y : W → ℂ) :
    test f g (purePower L y) = ∏ i, ∑ j, f (y j) * g i j := by
  rw [Fintype.prod_sum]
  simp only [test,purePower,map_prod,prod_mul_distrib]

/-- One row of the generic matrix on a vector. -/
def row (y : W → ℂ) (r : W) : Ring W := ∑ j, C (y j) * X (r,j)

/-- Coordinate of the generic matrix action, in row word `r`. -/
def coord (x : Packet W L) (r : L → W) : Ring W :=
  test C (fun i j => X (r i,j)) x

theorem coord_blocks (b : A → Packet W L) (r : A × L → W) :
    coord (blocks b) r = ∏ a, coord (b a) (fun i => r (a,i)) :=
  test_blocks _ _ _

theorem coord_cat (x : Packet W L) (y : Packet W M) (r : L ⊕ M → W) :
    coord (cat x y) r = coord x (r ∘ Sum.inl) * coord y (r ∘ Sum.inr) :=
  test_cat _ _ _ _

theorem coord_reorder (e : L ≃ M) (x : Packet W L) (r : M → W) :
    coord (reorder e x) r = coord x (r ∘ e) := test_reorder _ _ _ _

theorem coord_purePower (y : W → ℂ) (r : L → W) :
    coord (purePower L y) r = ∏ i, row y (r i) := test_purePower _ _ _

theorem coord_pureWord (x r : L → W) :
    coord (pureWord x) r = ∏ i, X (r i,x i) := test_pureWord _ _ _

theorem homogeneous_coord (x : Packet W L) (r : L → W) :
    (coord x r).IsHomogeneous (Fintype.card L) := by
  unfold coord test
  change _ ∈ homogeneousSubmodule (W × W) ℂ (Fintype.card L)
  apply Submodule.sum_mem
  intro u _
  have h : (∏ i, (X (r i,u i) : Ring W)).IsHomogeneous (Fintype.card L) := by
    simpa using IsHomogeneous.prod univ (fun i => (X (r i,u i) : Ring W))
      (fun _ => 1) (fun i _ => isHomogeneous_X ℂ _)
  simpa using (isHomogeneous_C (W × W) (x u)).mul h

theorem coord_specialize (x : Packet W L) (r : L → W) :
    eval (fun a : W × W => if a.1 = a.2 then (1 : ℂ) else 0) (coord x r) = x r := by
  unfold coord test
  rw [map_sum, sum_eq_single r]
  · simp
  · intro u _ hur
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hur
    rw [map_mul,map_prod,prod_eq_zero (mem_univ i),mul_zero]
    simp [Ne.symm hi]
  · simp

end SpechtRankExponents.MatrixTest
