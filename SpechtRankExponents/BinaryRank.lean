module

public import SpechtRankExponents.BinaryExtension

/-! Ordinary rank under restriction and extension. -/
@[expose] public section
noncomputable section
open Finset SpechtRankSeparation Module
open InvariantTensorRank.Tensor

namespace SpechtRankExponents.Binary
variable {I J : Type} [Fintype I] [Fintype J]

theorem rank_compress (X : Net.Array I) (Y : Net.Array J) (A : I → J → ℂ)
    (hA : ∀ x, X x = ∑ l, ∑ m, ∑ n,
      A (x 0) l * A (x 1) m * A (x 2) n * Y ![l,m,n]) :
    rank X ≤ rank Y := by
  obtain ⟨a,u,h⟩ := rank_spec Y
  apply InvariantTensorRank.Tensor.rank_le
  refine ⟨a,fun r i x => ∑ b, A x b * u r i b, ?_⟩
  intro x
  have he (l m n) : Y ![l,m,n] = ∑ r, a r * (u r 0 l * (u r 1 m * u r 2 n)) := by
    simpa [Fin.prod_univ_succ, mul_assoc] using h ![l,m,n]
  dsimp only
  rw [hA x]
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
  change _ = a r * ((A (x 0) n * u r 0 n) * ((A (x 1) m * u r 1 m) *
    ((A (x 2) l * u r 2 l) * 1)))
  ring

theorem rank_extension (N t j : ℕ) (c : ℕ → ℂ) :
    rank (extension N t j c) = rank (harmonicArray N t j c) := by
  let B := finBasis ℂ (Harmonic N t)
  refine le_antisymm (rank_compress _ _ (fun w i => B.repr (axis N t w) i) ?_)
    (rank_compress _ _ (fun i w => encode N t (B i) w) ?_)
  · exact fun x => Point.expand B (axis N t (x 0)) (axis N t (x 1)) (axis N t (x 2))
  · exact fun x => expand_axis j c (B (x 0)) (B (x 1)) (B (x 2))

end SpechtRankExponents.Binary
