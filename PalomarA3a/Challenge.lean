module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Cancellation and rank exponents of two-row Specht invariants

For a fixed limiting density in (0, 1/3], one variational formula
approximates the normalized log rank uniformly over the nonzero
invariant forms. The recurrence may depend on the spectral point.
The five statements below include two consequences for sparse sums
and for the cost of every coefficient list at a fixed degree.

The definitions reproduce the project and the bundled tensor and
Specht libraries identified in vendor/README.md. The coordinate
decomposition below witnesses existence of the ordinary rank.
-/

@[expose] public noncomputable section

open Finset Module Filter Topology Real

namespace InvariantTensorRank.Tensor

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable {I J : ι → Type*}

/-- A length-r decomposition over the ground field, allowing external coefficients. -/
def Decomposes (X : (∀ i, I i) → K) (r : ℕ) : Prop :=
  ∃ (a : Fin r → K) (u : Fin r → ∀ i, I i → K),
    ∀ x, X x = ∑ j, a j * ∏ i, u j i (x i)

omit [DecidableEq ι] in
theorem of_family (X : (∀ i, I i) → K) {T : Type*} [Fintype T] (a : T → K)
    (u : T → ∀ i, I i → K) (h : ∀ x, X x = ∑ j, a j * ∏ i, u j i (x i)) :
    Decomposes X (Fintype.card T) := by
  let e := Fintype.equivFin T
  refine ⟨fun j => a (e.symm j), fun j => u (e.symm j), fun x => ?_⟩
  rw [h]
  exact Fintype.sum_equiv e _ _ (by intro j; simp)

variable [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]

theorem coordinates (X : (∀ i, I i) → K) :
    Decomposes X (Fintype.card (∀ i, I i)) := by
  classical
  refine of_family X X (fun y i t => if t = y i then 1 else 0) fun x => ?_
  have eq_iff (y : ∀ i, I i) : (∀ i, x i = y i) ↔ x = y := funext_iff.symm
  simp [Finset.prod_boole, eq_iff]

/-- Least length of a decomposition into pure tensors. -/
def rank (X : (∀ i, I i) → K) : ℕ := by
  classical
  exact Nat.find (show ∃ r, Decomposes X r from ⟨_, coordinates X⟩)

/-- Tensor power, with the factors grouped by leg. -/
def power (X : (∀ i, I i) → K) (m : ℕ) : (∀ i, Fin m → I i) → K :=
  fun x => ∏ j, X fun i => x i j

/-- The (n + 1)-st root of the rank of the (n + 1)-st power. -/
def rootRank (X : (∀ i, I i) → K) (n : ℕ) : ℝ :=
  (rank (power X (n + 1)) : ℝ) ^ ((↑(n+1 : ℕ) : ℝ)⁻¹)

/-- Infimum of root ranks over the positive powers. -/
def asymptoticRank (X : (∀ i, I i) → K) : ℝ := ⨅ n : ℕ, rootRank X n

end InvariantTensorRank.Tensor

namespace SpechtRankSeparation

/-- Sum over all extensions by one new element. -/
def down {α : Type} [Fintype α] [DecidableEq α] (x : Finset α → ℂ) (s : Finset α) : ℂ :=
  ∑ i ∈ sᶜ, x (insert i s)

/-- Functions supported on the t-subsets with all completion sums zero. -/
def Harmonic (N t : ℕ) : Submodule ℂ (Finset (Fin N) → ℂ) where
  carrier := {x | (∀ s, s.card ≠ t → x s = 0) ∧ down x = 0}
  zero_mem' := by
    refine ⟨fun _ _ => rfl, ?_⟩
    funext s
    simp [down]
  add_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,k⟩
    constructor
    · exact fun s hs => by simp [hx s hs, hy s hs]
    · funext s
      simp only [down, Pi.add_apply, sum_add_distrib]
      change down x s + down y s = _
      rw [h,k]; simp
  smul_mem' := by
    rintro a x ⟨hx,h⟩
    constructor
    · exact fun s hs => by simp [hx s hs]
    · funext s
      simp only [down, Pi.smul_apply, smul_eq_mul]
      rw [← mul_sum]
      change a * down x s = _
      rw [h]; simp

/-- The form at index j, summed over four disjoint sets. -/
def F (N t j : ℕ) (x y z : Harmonic N t) : ℂ :=
  ∑ Z ∈ univ.powersetCard (t-2*j),
    ∑ A ∈ Zᶜ.powersetCard j,
      ∑ B ∈ (Z ∪ A)ᶜ.powersetCard j,
        ∑ C ∈ (Z ∪ A ∪ B)ᶜ.powersetCard j,
          x.val (Z ∪ A ∪ B) * y.val (Z ∪ B ∪ C) * z.val (Z ∪ C ∪ A)

/-- A linear combination through index J. -/
def T (N t J : ℕ) (c : ℕ → ℂ) (x y z : Harmonic N t) : ℂ :=
  ∑ j ∈ range (J+1), c j * F N t j x y z

/-- Functions on triples from the harmonic space. -/
abbrev CForm (N t : ℕ) := Harmonic N t → Harmonic N t → Harmonic N t → ℂ

/-- Three arguments with a common domain. -/
abbrev Array3 (A : Type) := A → A → A → ℂ

section
open scoped Classical

/-- A nonnegative normalized tensor functional on all finite rectangular shapes.
It preserves tensor products, is subadditive and is monotone under restriction.
Direct-sum additivity is imposed separately in Spectrum. -/
structure Point where
  val : ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K], (I → J → K → ℂ) → ℝ
  nonneg : ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (f : I → J → K → ℂ),
    0 ≤ val f
  zero : ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K],
    val (fun (_ : I) (_ : J) (_ : K) => (0 : ℂ)) = 0
  diagonal : ∀ (I : Type) [Fintype I],
    val (fun x y z : I => if x=y ∧ y=z then (1:ℂ) else 0) = Fintype.card I
  tensor : ∀ {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K]
    [Fintype L] [Fintype M] [Fintype N] (f : I → J → K → ℂ) (g : L → M → N → ℂ),
    val (fun (i : I × L) (j : J × M) (k : K × N) =>
      f i.1 j.1 k.1 * g i.2 j.2 k.2) = val f * val g
  add : ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f g : I → J → K → ℂ),
    val (fun i j k => f i j k + g i j k) ≤ val f + val g
  map : ∀ {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K]
    [Fintype L] [Fintype M] [Fintype N] (f : I → J → K → ℂ)
    (x : L → I → ℂ) (y : M → J → ℂ) (z : N → K → ℂ),
    val (fun a b c => ∑ i, ∑ j, ∑ k, x a i * y b j * z c k * f i j k) ≤ val f

end

namespace Point

/-- Value on the coordinates of a form in a fixed basis. -/
def price (φ : Point) (n t : ℕ) (f : Array3 (Harmonic n t)) : ℝ :=
  let B := finBasis ℂ (Harmonic n t)
  φ.val (fun i j k => f (B i) (B j) (B k))

end Point

namespace TwoRow
variable {N t : ℕ}

/-- An ordered family of t disjoint pairs. -/
abbrev Columns (N t : ℕ) := (Fin t × Bool) ↪ Fin N

/-- The difference of the two membership indicators in a pair. -/
def signAt (p : Columns N t) (s : Finset (Fin N)) (i : Fin t) : ℂ :=
  (if p (i,false) ∈ s then 1 else 0) - (if p (i,true) ∈ s then 1 else 0)

/-- The column alternation on a t-subset, extended by zero. -/
def polytabloid (p : Columns N t) (s : Finset (Fin N)) : ℂ :=
  if s.card = t then ∏ i, signAt p s i else 0

/-- The two-row Specht module as the span of polytabloids. -/
def specht (N t : ℕ) : Submodule ℂ (Finset (Fin N) → ℂ) :=
  Submodule.span ℂ (Set.range (polytabloid (N := N) (t := t)))

end TwoRow
end SpechtRankSeparation

namespace SpechtRankExponents
open SpechtRankSeparation Polynomial

section
open scoped Classical

/-- some z denotes [1:z], and none denotes [0:1]. -/
abbrev P1 := Option ℂ

/-- Coefficient pairing in the monomial basis. -/
def pair (c : ℕ → ℂ) (g : ℂ[X]) : ℂ := g.sum (fun i a => a * c i)

/-- A degree-k homogeneous recurrence. Its affine polynomial times each
polynomial of degree at most D-k pairs to zero with c. -/
def Annihilates (D : ℕ) (c : ℕ → ℂ) (k : ℕ) (g : ℂ[X]) : Prop :=
  k ≤ D ∧ g.natDegree ≤ k ∧ ∀ Q : ℂ[X], Q.natDegree ≤ D - k → pair c (g * Q) = 0

/-- Order of vanishing, including the degree deficit at infinity. -/
def ordAt (k : ℕ) (g : ℂ[X]) : P1 → ℕ
  | some z => g.rootMultiplicity z
  | none => k - g.natDegree

/-- Distinct projective roots of the degree-k form. -/
def centers (k : ℕ) (g : ℂ[X]) : Finset P1 :=
  g.roots.toFinset.image some ∪ (if g.natDegree < k then {none} else ∅)

/-- Taylor coefficient i of the j-th monomial in the chart at p. -/
def jet (D : ℕ) (p : P1) (i j : ℕ) : ℂ :=
  match p with
  | some z => (taylor z (X ^ j)).coeff i
  | none => if i + j = D then 1 else 0

/-- The corresponding Taylor coefficient of the tensor curve. -/
def harmonicJet (N n : ℕ) (p : P1) (i : ℕ) : CForm N n :=
  T N n (n/2) (jet (n/2) p i)

/-- Largest profile value at the normalized root multiplicities,
for each nonzero recurrence of positive degree at most D. -/
def jetCosts (b : P1 → ℝ → ℝ) (D : ℕ) (c : ℕ → ℂ) : Set ℝ :=
  {v | ∃ (k : ℕ) (f : ℂ[X]), 0 < k ∧ f ≠ 0 ∧ Annihilates D c k f ∧
    ∃ p ∈ centers k f, v = b p ((ordAt k f p : ℝ) / D) ∧
      ∀ q ∈ centers k f, b q ((ordAt k f q : ℝ) / D) ≤ v}

/-- Infimum of these maxima for one spectral point. -/
def jetCost (b : P1 → ℝ → ℝ) (D : ℕ) (c : ℕ → ℂ) : ℝ :=
  sInf (jetCosts b D c)

/-- Occupied indices from 0 through D. -/
def coeffSupport (D : ℕ) (c : ℕ → ℂ) : Finset ℕ :=
  (range (D+1)).filter (fun i => c i ≠ 0)

/-- Largest value of v on the occupied indices. -/
def occupiedMax (D : ℕ) (c : ℕ → ℂ) (v : ℕ → ℝ) : ℝ :=
  ⨆ i : ↥(coeffSupport D c), v i.val

end

namespace Block

/-- Stable sizes with fixed limiting positive density and N tending to infinity. -/
structure Sizes (α : ℝ) (N t : ℕ → ℕ) : Prop where
  pos : 0 < α
  stable : α ≤ 1/3
  large : Tendsto N atTop atTop
  density : Tendsto (fun l => (t l:ℝ) / N l) atTop (𝓝 α)
  valid : ∀ᶠ l in atTop, 3*t l ≤ N l

/-- Base-two logarithm of the spectral price of a Taylor coefficient. -/
def jetLog (φ : Point) (N t : ℕ) (p : P1) (i : ℕ) :=
  logb 2 (φ.price N t (harmonicJet N t p i))

/-- Logarithmic block penalty, zero at order zero. -/
def fee (s : ℝ) (d : ℕ) := if s = 0 then 0 else logb 2 (d+1)

/-- Feasible number x of copies per unit size for a block with parameters
(n, 2d) and Taylor order i. The inequalities budget degree, spare sites and order. -/
structure Fits (α s : ℝ) (n d i : ℕ) (x : ℝ) : Prop where
  degree : 0 < d
  stable : 6*d ≤ n
  index : i ≤ d
  pos : 0 < x
  count : x*d ≤ α/2
  spare : x*(n-6*(d:ℝ)) ≤ 1-3*α
  order : x*i ≤ s*α/2

/-- The feasible log scores after the block penalty, together with zero. -/
def scores (φ : Point) (α : ℝ) (p : P1) (s : ℝ) : Set ℝ :=
  {z | z=0 ∨ ∃ (n d i : ℕ) (x : ℝ), Fits α s n d i x ∧
    z = x * (jetLog φ n (2*d) p i - fee s d)}

/-- Block formula for the limiting Taylor profile b at p and order fraction s. -/
def envelope (φ : Point) (α : ℝ) (p : P1) (s : ℝ) := sSup (scores φ α p s)

/-- Minimum of the two endpoint profiles at complementary orders. -/
def endpointProfile (φ : Point) (α s : ℝ) : ℝ :=
  min (envelope φ α (some 0) s) (envelope φ α none (1-s))

end Block

namespace Net
open Block
variable {I J K L M N : Type} {Ω : Type*} {D : ℕ}

/-- Complex array with three legs on one common finite index set. -/
abbrev Array (I : Type) := (Fin 3 → I) → ℂ

/-- Evaluation of the array as a three-argument function. -/
def value (φ : Point) {I : Type} [Fintype I] (X : Array I) : ℝ :=
  φ.val (fun a b c => X ![a,b,c])

/-- Direct sum, zero away from the two blocks. -/
def blockSum (f : I → J → K → ℂ) (g : L → M → N → ℂ) :
    I ⊕ L → J ⊕ M → K ⊕ N → ℂ
  | .inl i, .inl j, .inl k => f i j k
  | .inr l, .inr m, .inr n => g l m n
  | _, _, _ => 0

/-- Additivity for direct sums of arbitrary shapes. -/
def DirectSumAdditive (φ : Point) : Prop :=
  ∀ {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M]
    [Fintype N] (f : I → J → K → ℂ) (g : L → M → N → ℂ),
      φ.val (blockSum f g) = φ.val f + φ.val g

/-- All points satisfying the direct-sum identity. -/
abbrev Spectrum := {φ : Point // DirectSumAdditive φ}

/-- Underlying point of a member of the full spectrum. -/
def classicalSpectrum : {φ : Point // DirectSumAdditive φ} → Point := Subtype.val

/-- Extend a length D+1 vector by zero. -/
def pad (v : Fin (D+1) → ℂ) (i : ℕ) : ℂ := if h : i < D+1 then v ⟨i,h⟩ else 0

/-- Supremum of the recurrence costs over the indicated family of points. -/
def fullCost (Φ : Ω → Point) (α : ℝ) (D : ℕ) (v : Fin (D+1) → ℂ) : ℝ :=
  ⨆ x, jetCost (envelope (Φ x) α) D (pad v)

/-- Supremum of the endpoint minima, using one point for both endpoints. -/
def endpointSup (Φ : Ω → Point) (α s : ℝ) : ℝ := ⨆ x, endpointProfile (Φ x) α s

namespace Full
variable {n : ℕ}

/-- Subspace of functions on subsets. -/
abbrev RowSpace (n : ℕ) := Submodule ℂ (Finset (Fin n) → ℂ)

/-- Functions of three vectors from W. -/
abbrev RowForm (W : RowSpace n) := W → W → W → ℂ

/-- Trilinearity and invariance under simultaneous permutations. -/
def IsInvariant (W : RowSpace n) (f : RowForm W) : Prop :=
  (∀ g : W ≃ₗ[ℂ] W, (∃ σ : Equiv.Perm (Fin n), ∀ x : W, ∀ s : Finset (Fin n),
    (g x).val (s.map σ.toEmbedding) = x.val s) →
    ∀ x y z, f (g x) (g y) (g z) = f x y z) ∧
  (∀ (a : ℂ) x x' y z, f (a • x + x') y z = a * f x y z + f x' y z) ∧
  (∀ (a : ℂ) x y y' z, f x (a • y + y') z = a * f x y z + f x y' z) ∧
  (∀ (a : ℂ) x y z z', f x y (a • z + z') = a * f x y z + f x y z')

/-- The index-i intersection form restricted to W. -/
def intersection (W : RowSpace n) (k i : ℕ) : RowForm W := fun x y z =>
  ∑ Z ∈ univ.powersetCard (k-2*i),
    ∑ A ∈ Zᶜ.powersetCard i,
      ∑ B ∈ (Z ∪ A)ᶜ.powersetCard i,
        ∑ C ∈ (Z ∪ A ∪ B)ᶜ.powersetCard i,
          x.val (Z ∪ A ∪ B) * y.val (Z ∪ B ∪ C) * z.val (Z ∪ C ∪ A)

/-- The array of a form in the chosen finite basis. -/
def rowArray (W : RowSpace n) (f : RowForm W) : Array (Fin (finrank ℂ W)) :=
  let B := finBasis ℂ W
  fun a => f (B (a 0)) (B (a 1)) (B (a 2))

end Full
end Net
end SpechtRankExponents

namespace PalomarA3a
open SpechtRankSeparation.TwoRow InvariantTensorRank.Tensor
open SpechtRankExponents SpechtRankExponents.Block SpechtRankExponents.Net
open SpechtRankExponents.Net.Full

variable {n k D : ℕ} {α ε : ℝ} {N t : ℕ → ℕ}

/-- The maximum spectral value equals the asymptotic rank, even for zero arrays. -/
theorem spectral_maximum {I : Type} [Fintype I] (X : SpechtRankExponents.Net.Array I) :
    IsGreatest (Set.range fun φ : Spectrum => value φ.val X) (asymptoticRank X) := by
  sorry

/-- Every invariant trilinear form has a unique intersection expansion, including at k = 0. -/
theorem specht_expansion (hn : 3*k ≤ n) :
    ∀ f : RowForm (specht n k), IsInvariant (specht n k) f →
      ∃! v : Fin (k/2+1) → ℂ, f = ∑ i, v i • intersection (specht n k) k i.val := by
  sorry

/-- Theorem 16.2. One size threshold works for all nonzero invariant forms
and all ranks between the asymptotic and ordinary ranks. -/
theorem specht_variational (h : Sizes α N t) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ f : RowForm (specht (N l) (t l)),
      IsInvariant (specht (N l) (t l)) f → f ≠ 0 →
      ∃ v : Fin (t l/2+1) → ℂ,
        f = ∑ i, v i • intersection (specht (N l) (t l)) (t l) i.val ∧
        v ≠ 0 ∧ ∀ r : ℝ, asymptoticRank (rowArray (specht (N l) (t l)) f) ≤ r →
          r ≤ InvariantTensorRank.Tensor.rank (rowArray (specht (N l) (t l)) f) →
          |logb 2 r / N l - fullCost classicalSpectrum α (t l/2) v| < ε := by
  sorry

/-- Theorem 18.4. For sublinear support the normalized log rank approaches
both the largest occupied endpoint exponent and the largest occupied log rank
on the same scale. The support bound is fixed before the coefficients. -/
theorem specht_sparse (h : Sizes α N t) {w : ℕ → ℕ}
    (hw : Tendsto (fun D => (w D : ℝ)/D) atTop (𝓝 0)) (hε : 0 < ε)
    (R : ∀ {I : Type} [Fintype I], SpechtRankExponents.Net.Array I → ℝ)
    (hR : ∀ {I : Type} [Fintype I] (X : SpechtRankExponents.Net.Array I), asymptoticRank X ≤ R X ∧ R X ≤ InvariantTensorRank.Tensor.rank X) :
    ∀ᶠ l in atTop, ∀ v : Fin (t l/2+1) → ℂ, v ≠ 0 →
      (coeffSupport (t l/2) (pad v)).card ≤ w (t l/2) →
        let W := specht (N l) (t l)
        let F := intersection W (t l)
        let f := ∑ i, v i • F i.val
        let a := logb 2 (R (rowArray W f)) / N l
        |a - occupiedMax (t l/2) (pad v)
          (fun i => endpointSup classicalSpectrum α ((i:ℝ)/(t l/2:ℕ)))| < ε ∧
        |a - logb 2 (occupiedMax (t l/2) (pad v)
          (fun i => R (rowArray W (F i)))) / N l| < ε := by
  sorry

/-- Theorem 20.1. At fixed density and degree, at most D+1 points suffice
simultaneously for all nonzero vectors. The same cost is the largest active
weight in a single rational basis with a rational coordinate map. -/
theorem common_spectrum_and_basis
    (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) :
    ∃ (S : Finset Spectrum) (hS : S.Nonempty)
      (B : Basis (Fin (D+1)) ℂ (Fin (D+1) → ℂ)) (A : Fin (D+1) → Fin (D+1) → ℚ),
      let w := fun i => fullCost classicalSpectrum α D (B i)
      S.card ≤ D+1 ∧ (∀ i j, ∃ q : ℚ, B i j = q) ∧ Monotone w ∧
      w (Fin.last D) = (⨆ x, envelope (classicalSpectrum x) α none 1) ∧
      (∀ v i, B.repr v i = ∑ j, (A i j : ℂ) * v j) ∧
      (∀ v, v ≠ 0 →
        fullCost classicalSpectrum α D v = S.sup' hS (fun x => jetCost (envelope (classicalSpectrum x) α) D (pad v)) ∧
        IsGreatest {z | ∃ i, B.repr v i ≠ 0 ∧ w i = z} (fullCost classicalSpectrum α D v)) := by
  sorry

end PalomarA3a
