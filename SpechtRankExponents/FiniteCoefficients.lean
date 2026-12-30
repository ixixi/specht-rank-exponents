module

public import SpechtRankExponents.Basic
public import Mathlib.Data.Fintype.Pi

/-! Explicit arrays for the two finite transfers. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace SpechtRankExponents

variable {I J K : Type} {d : ℕ}

/-- The coefficient of order `h` in a grouped tensor power. -/
def powerCoefficient (X : Fin (d+1) → I → J → K → ℂ) (m h : ℕ) :
    (Fin m → I) → (Fin m → J) → (Fin m → K) → ℂ :=
  fun x y z => ∑ b : Fin m → Fin (d+1), (if ∑ a, (b a).val = h then (1:ℂ) else 0) *
    ∏ a, X (b a) (x a) (y a) (z a)

/-- Testing the `m`-fold tensor power after multiplication by the monomial
whose second-variable exponent is `q`. -/
def monomialTest (X : Fin (d+1) → I → J → K → ℂ) (m : ℕ) (c : ℕ → ℂ) (q : ℕ) :
    (Fin m → I) → (Fin m → J) → (Fin m → K) → ℂ :=
  fun x y z => ∑ b : Fin m → Fin (d+1), c ((∑ a, (b a).val) + q) *
    ∏ a, X (b a) (x a) (y a) (z a)

end SpechtRankExponents
