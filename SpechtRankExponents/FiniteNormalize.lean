module

public import SpechtRankExponents.FiniteTransfer
public import SpechtRankExponents.Residue

/-! Normalizing a simultaneous row contraction before using the inverse lemma. -/
@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace SpechtRankExponents.MatrixTest

variable {W A Γ : Type} [Fintype W] [Fintype A] [LinearOrderedCommGroupWithZero Γ]
  {d m D : ℕ}

theorem choose_signal (v : Valuation (FieldOf W) Γ) (hv : ∀ p, v (embed W p) ≤ 1)
    (y : A → W → ℂ) : ∃ ξ : W → ℂ, (∀ j, signal ξ j ≠ 0) ∧
    ∀ a i, v (embed W (row (y a) i)) ≤ v (∑ j, signal ξ j * algebraMap ℂ (FieldOf W) (y a j)) := by
  let Z : A ⊕ W → W → FieldOf W := Sum.elim
    (fun a i => embed W (row (y a) i)) (fun j i => embed W (MvPolynomial.X (i,j)))
  obtain ⟨ξ,hξ⟩ := choose_row v (bounded_complex v hv) Z
  refine ⟨ξ,fun j => ?_,fun a i => ?_⟩
  · have hn : embed W (MvPolynomial.X (j,j)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Ring W) (FieldOf W))).mpr
        (MvPolynomial.X_ne_zero _)
    exact v.pos_iff.mp ((v.pos_iff.mpr hn).trans_le (hξ (.inr j) j))
  · rw [row_identity]
    exact hξ (.inl a) i

abbrev Alphabet (d : ℕ) := Fin (d+1)

def localRow (d : ℕ) (p : P1) (i : ℕ) : Alphabet d → ℂ := fun j => jet d p i j

theorem normalized_test (v : Valuation (FieldOf (Alphabet d)) Γ)
    (hv : ∀ p, v (embed (Alphabet d) p) ≤ 1) (a : A → P1 × ℕ) (m : ℕ) (c : ℕ → ℂ) :
    ∃ (f : (FieldOf (Alphabet d))[X]) (t : Γ), f.natDegree ≤ d ∧
      (∀ j, v (f.coeff j) ≤ 1) ∧ (∃ j, v (f.coeff j) = 1) ∧
      (∀ l i, v (embed (Alphabet d) (row (localRow d (a l).1 (a l).2) i)) ≤
        v (valJet d f (a l).1 (a l).2) * t) ∧
      ∀ q, ∃ r, v (valMeasurement (m*d) (f^m) c q) * t^m ≤
        v (embed (Alphabet d) (coord (probe d m c q) r)) := by
  let y (l : A) := localRow d (a l).1 (a l).2
  obtain ⟨ξ,hn,hξ⟩ := choose_signal v hv y
  obtain ⟨k,_,hk⟩ := univ.exists_max_image (fun j => v (signal ξ j)) univ_nonempty
  let b := signal ξ k
  have hb : v b ≠ 0 := (v.pos_iff.mpr (hn k)).ne'
  let z (j : Alphabet d) := signal ξ j / b
  refine ⟨series z,v b,series_degree _,fun j => ?_,⟨k.val,?_⟩,fun l i => ?_,fun q => ?_⟩
  · by_cases hj : j < d+1
    · rw [show j = (⟨j,hj⟩ : Alphabet d).val from rfl,series_coeff]
      unfold z
      rw [map_div₀,div_le_one₀ (v.pos_iff.mpr (hn k))]
      exact hk _ (mem_univ _)
    rw [coeff_eq_zero_of_natDegree_lt ((series_degree z).trans_lt (by omega)),map_zero]
    exact zero_le_one
  · rw [series_coeff]
    unfold z b
    rw [div_self (hn k),map_one]
  · refine (hξ l i).trans_eq ?_
    rw [series_jet,← map_mul,sum_mul]
    apply congrArg v
    apply sum_congr rfl
    intro j _
    unfold z
    rw [mul_right_comm,div_mul_cancel₀ _ (hn k)]
    rfl
  · obtain ⟨r,hr⟩ := test_signal_le v hv ξ (probe d m c q)
    refine ⟨r,?_⟩
    rw [power_probe]
    unfold z
    rw [test_div,map_div₀,map_pow,div_mul_cancel₀ _ (pow_ne_zero m hb)]
    exact hr

end SpechtRankExponents.MatrixTest
