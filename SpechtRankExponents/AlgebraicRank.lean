module

public import SpechtRankExponents.BinaryDefs
public import SpechtRankExponents.AlgebraicOrbit

/-! Field automorphisms and the ordinary rank of harmonic forms.
No invariance of a spectral point is used. -/
@[expose] public section
noncomputable section
open Finset SpechtRankSeparation Module
open InvariantTensorRank.Tensor
open scoped Classical

namespace SpechtRankExponents.Binary

variable {N t : ℕ}

/-- The harmonic equations are preserved coefficientwise. -/
def conjHarmonic (σ : ℂ ≃+* ℂ) (x : Harmonic N t) : Harmonic N t :=
  ⟨σ ∘ x.val, by
    constructor
    · intro s hs
      simp only [Function.comp_apply, x.property.1 s hs, map_zero]
    · funext s
      have h := congrArg σ (congrFun x.property.2 s)
      simpa only [down, Function.comp_apply, map_sum, Pi.zero_apply, map_zero] using h⟩

theorem conjHarmonic_inverse (σ : ℂ ≃+* ℂ) (x : Harmonic N t) :
    conjHarmonic σ (conjHarmonic σ.symm x) = x := by
  refine Subtype.ext ?_
  funext s
  exact σ.apply_symm_apply _

theorem F_conjugate (σ : ℂ ≃+* ℂ) (j : ℕ) (x y z : Harmonic N t) :
    F N t j (conjHarmonic σ x) (conjHarmonic σ y) (conjHarmonic σ z) = σ (F N t j x y z) := by
  simp only [F, conjHarmonic, Function.comp_apply, map_sum, map_mul]

theorem T_conjugate (σ : ℂ ≃+* ℂ) (j : ℕ) (c : ℕ → ℂ) (x y z : Harmonic N t) :
    T N t j (σ ∘ c) x y z =
      σ (T N t j c (conjHarmonic σ.symm x) (conjHarmonic σ.symm y) (conjHarmonic σ.symm z)) := by
  simp only [T, F_conjugate, Function.comp_apply, map_sum, map_mul, RingEquiv.apply_symm_apply]

theorem array_rank_conjugate_le (σ : ℂ ≃+* ℂ) {I : Type} [Fintype I] (X : Net.Array I) :
    rank (σ ∘ X) ≤ rank X := by
  obtain ⟨a,u,h⟩ := rank_spec X
  apply InvariantTensorRank.Tensor.rank_le
  exact ⟨σ ∘ a, fun j i k => σ (u j i k), fun x => by
    simp only [Function.comp_apply, h x, map_sum, map_mul, map_prod]⟩

theorem rank_harmonic_sample_le (N t j : ℕ) (c : ℕ → ℂ) {I : Type} [Fintype I]
    (U : I → Harmonic N t) :
    rank (fun x : Fin 3 → I => T N t j c (U (x 0)) (U (x 1)) (U (x 2))) ≤
      rank (harmonicArray N t j c) := by
  let B := finBasis ℂ (Harmonic N t)
  obtain ⟨a,u,h⟩ := rank_spec (harmonicArray N t j c)
  apply InvariantTensorRank.Tensor.rank_le
  refine ⟨a,fun r i x => ∑ b, B.repr (U x) b * u r i b, ?_⟩
  intro x
  have he (l m n) : T N t j c (B l) (B m) (B n) =
      ∑ r, a r * (u r 0 l * (u r 1 m * u r 2 n)) := by
    simpa [harmonicArray, B, Fin.prod_univ_succ, mul_assoc] using h ![l,m,n]
  dsimp only
  rw [Point.expand B]
  simp only [he, Fin.prod_univ_succ, sum_mul, mul_sum]
  conv_lhs =>
    rw [sum_comm]
    arg 2
    ext
    rw [sum_comm]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro l _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro m _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro r _
  change _ = a r * ((B.repr (U (x 0)) n * u r 0 n) * ((B.repr (U (x 1)) m * u r 1 m) *
    ((B.repr (U (x 2)) l * u r 2 l) * 1)))
  ring


theorem rank_harmonic_conjugate_le (σ : ℂ ≃+* ℂ) (N t j : ℕ) (c : ℕ → ℂ) :
    rank (harmonicArray N t j (σ ∘ c)) ≤ rank (harmonicArray N t j c) := by
  let U := conjHarmonic σ.symm ∘ finBasis ℂ (Harmonic N t)
  let X := fun x : Fin 3 → Fin (finrank ℂ (Harmonic N t)) =>
    T N t j c (U (x 0)) (U (x 1)) (U (x 2))
  have he : harmonicArray N t j (σ ∘ c) = σ ∘ X := by
    funext x
    exact T_conjugate σ j c _ _ _
  rw [he]
  exact (array_rank_conjugate_le σ X).trans (rank_harmonic_sample_le N t j c U)

theorem rank_harmonic_conjugate (σ : ℂ ≃+* ℂ) (N t j : ℕ) (c : ℕ → ℂ) :
    rank (harmonicArray N t j (σ ∘ c)) = rank (harmonicArray N t j c) := by
  refine le_antisymm (rank_harmonic_conjugate_le σ N t j c) ?_
  simpa only [Function.comp_def, RingEquiv.symm_apply_apply] using
    rank_harmonic_conjugate_le σ.symm N t j (σ ∘ c)

end SpechtRankExponents.Binary
