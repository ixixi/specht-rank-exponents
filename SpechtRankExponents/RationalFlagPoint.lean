module

public import SpechtRankSeparation.Spectral

/-! The action of arbitrary field automorphisms on spectral points, including
the full family of direct-sum additive points. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents.Net

variable {I J K L M N : Type} {Ω : Type*}

/-- Conjugate a normalized point by pulling back the entries of the array. -/
def conjugatePoint (σ : ℂ ≃+* ℂ) (φ : Point) : Point where
  val f := φ.val (fun i j k => σ.symm (f i j k))
  nonneg _ := φ.nonneg _
  zero I J K := by simp only [map_zero]; exact φ.zero I J K
  diagonal I := by
    simp only [apply_ite σ.symm,map_zero,map_one]
    exact φ.diagonal I
  tensor f g := by
    simp only [map_mul]
    exact φ.tensor (fun i j k => σ.symm (f i j k)) (fun l m n => σ.symm (g l m n))
  add f g := by
    simp only [map_add]
    exact φ.add (fun i j k => σ.symm (f i j k)) (fun i j k => σ.symm (g i j k))
  map f x y z := by
    simp only [map_sum,map_mul]
    exact φ.map (fun i j k => σ.symm (f i j k)) (fun l i => σ.symm (x l i))
      (fun m j => σ.symm (y m j)) (fun n k => σ.symm (z n k))

theorem conjugatePoint_inverse (σ : ℂ ≃+* ℂ) (φ : Point) :
    conjugatePoint σ.symm (conjugatePoint σ φ) = φ := by
  cases φ
  unfold conjugatePoint
  simp only [RingEquiv.symm_symm,RingEquiv.symm_apply_apply]

def ConjugationClosed (Φ : Ω → Point) : Prop :=
  ∀ (σ : ℂ ≃+* ℂ) (x : Ω), ∃ y, Φ y = conjugatePoint σ (Φ x)

/-- Rectangular direct sum, with zero values in the six mixed blocks. -/
def blockSum (f : I → J → K → ℂ) (g : L → M → N → ℂ) :
    I ⊕ L → J ⊕ M → K ⊕ N → ℂ
  | .inl i, .inl j, .inl k => f i j k
  | .inr l, .inr m, .inr n => g l m n
  | _, _, _ => 0

/-- This additional law distinguishes the classical spectrum from the
weaker class sufficient for individual profile estimates. -/
def DirectSumAdditive (φ : Point) : Prop :=
  ∀ {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M]
    [Fintype N] (f : I → J → K → ℂ) (g : L → M → N → ℂ),
      φ.val (blockSum f g) = φ.val f + φ.val g

theorem DirectSumAdditive.conjugate {φ : Point} (hφ : DirectSumAdditive φ) (σ : ℂ ≃+* ℂ) :
    DirectSumAdditive (conjugatePoint σ φ) := by
  intro I J K L M N _ _ _ _ _ _ f g
  have he : (fun i j k => σ.symm (blockSum f g i j k)) =
      blockSum (fun i j k => σ.symm (f i j k)) (fun l m n => σ.symm (g l m n)) := by
    funext i j k
    cases i <;> cases j <;> cases k <;> simp [blockSum]
  change φ.val (fun i j k => σ.symm (blockSum f g i j k)) = _
  rw [he,hφ]
  rfl

/-- All normalized direct-sum additive points on finite complex arrays. -/
def classicalSpectrum : {φ : Point // DirectSumAdditive φ} → Point := Subtype.val

/-- Each field automorphism induces a permutation of the full spectrum. -/
def classicalPermutation (σ : ℂ ≃+* ℂ) : Equiv.Perm {φ : Point // DirectSumAdditive φ} where
  toFun x := ⟨conjugatePoint σ x.val,DirectSumAdditive.conjugate x.property σ⟩
  invFun x := ⟨conjugatePoint σ.symm x.val,DirectSumAdditive.conjugate x.property σ.symm⟩
  left_inv x := Subtype.ext (conjugatePoint_inverse σ x.val)
  right_inv x := Subtype.ext (conjugatePoint_inverse σ.symm x.val)

theorem classicalSpectrum_closed : ConjugationClosed classicalSpectrum :=
  fun σ x => ⟨classicalPermutation σ x,rfl⟩

/-- The same conclusion works with any indexing of the full spectrum. -/
theorem conjugationClosed_of_full {Φ : Ω → Point}
    (h : ∀ φ, (∃ x, Φ x = φ) ↔ DirectSumAdditive φ) : ConjugationClosed Φ :=
  fun σ x => (h _).mpr (DirectSumAdditive.conjugate ((h _).mp ⟨x,rfl⟩) σ)

end SpechtRankExponents.Net
