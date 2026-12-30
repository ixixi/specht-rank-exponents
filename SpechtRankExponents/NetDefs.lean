module

public import SpechtRankSeparation.SpectralBasis
public import InvariantTensorRank.Blocks
public import Mathlib.Data.Fin.VecNotation

/-! Three-legged tensors viewed in the indexing conventions for
permutation invariants and for spectral points. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation
namespace SpechtRankExponents.Net

abbrev Array (I : Type) := (Fin 3 → I) → ℂ

/-- The point is evaluated on the array with the three legs separated. -/
def value (φ : Point) {I : Type} [Fintype I] (X : Array I) : ℝ :=
  φ.val (fun a b c => X ![a,b,c])

end SpechtRankExponents.Net
