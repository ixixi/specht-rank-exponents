module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.LinearAlgebra.Span.Basic

/-! Binary forms are represented by their chart at u = 1 and a degree bound.
The degree bound records the multiplicity at infinity. -/
@[expose] public section
noncomputable section
open Polynomial
open scoped Classical

namespace SpechtRankExponents

/-- In this chart, `some z` represents [1:z] and `none` represents [0:1]. -/
abbrev P1 := Option ℂ

/-- Pairing with the coefficient functional, without binomial weights. -/
def pair (c : ℕ → ℂ) (g : ℂ[X]) : ℂ := g.sum (fun i a => a * c i)

/-- We allow zero and constants here so that kernels and gcds need no special cases. -/
def Annihilates (D : ℕ) (c : ℕ → ℂ) (k : ℕ) (g : ℂ[X]) : Prop :=
  k ≤ D ∧ g.natDegree ≤ k ∧ ∀ Q : ℂ[X], Q.natDegree ≤ D - k → pair c (g * Q) = 0

/-- Multiplicity of a projective root, used on nonzero forms of degree k. -/
def ordAt (k : ℕ) (g : ℂ[X]) : P1 → ℕ
  | some z => g.rootMultiplicity z
  | none => k - g.natDegree

def centers (k : ℕ) (g : ℂ[X]) : Finset P1 :=
  g.roots.toFinset.image some ∪ (if g.natDegree < k then {none} else ∅)

/-- Homogeneous divisibility, including the factor at infinity. -/
def FormDvd (j : ℕ) (f : ℂ[X]) (k : ℕ) (g : ℂ[X]) : Prop :=
  j ≤ k ∧ ∃ q : ℂ[X], q.natDegree ≤ k - j ∧ g = f * q

def MinimalAnnihilator (D : ℕ) (c : ℕ → ℂ) (k : ℕ) (g : ℂ[X]) : Prop :=
  g ≠ 0 ∧ Annihilates D c k g ∧
    ∀ (j : ℕ) (f : ℂ[X]), j < k → Annihilates D c j f → ¬FormDvd j f k g

/-- One Taylor coefficient of each degree-D monomial, in the selected chart. -/
def jet (D : ℕ) (p : P1) (i j : ℕ) : ℂ :=
  match p with
  | some z => (taylor z (X ^ j)).coeff i
  | none => if i + j = D then 1 else 0

end SpechtRankExponents
