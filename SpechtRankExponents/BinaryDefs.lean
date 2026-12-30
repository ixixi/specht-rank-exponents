module

public import SpechtRankExponents.NetDefs

/-! Harmonic trilinear forms in the coordinates of a fixed basis. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Module
namespace SpechtRankExponents.Binary

def harmonicArray (N t j : ℕ) (c : ℕ → ℂ) :
    Net.Array (Fin (finrank ℂ (Harmonic N t))) :=
  let B := finBasis ℂ (Harmonic N t)
  fun a => T N t j c (B (a 0)) (B (a 1)) (B (a 2))

theorem value_harmonicArray (φ : Point) (N t j : ℕ) (c : ℕ → ℂ) :
    Net.value φ (harmonicArray N t j c) = φ.price N t (T N t j c) := rfl

end SpechtRankExponents.Binary
