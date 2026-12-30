module

public import SpechtRankExponents.ProductTest

/-! The logarithmic form of the one-block replacement bound. -/
@[expose] public section
noncomputable section
open Finset SpechtRankSeparation Real
open scoped Classical

namespace SpechtRankExponents.MatrixTest
variable {I J K W A : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype W]
  [Fintype A] [Nonempty W] [Nonempty A] {m : ℕ} {M : ℝ}

omit [Nonempty W] in
theorem price_zero (X : W → I → J → K → ℂ) (φ : Point) (L : Type) [Fintype L] :
    price X φ (0 : Packet W L) = 0 := by
  unfold price
  rw [map_zero]
  exact φ.zero _ _ _

/-- Any upper bound for the nonzero candidates may be used. -/
theorem product_log (X : W → I → J → K → ℂ) (φ : Point)
    (hm : 0 < m) {y : A → W → ℂ} (hy : ∀ i, ∑ j, y i j • X j ≠ 0)
    {S : Set (Packet W (Fin m))} (hs : ∃ b ∈ S, b ≠ 0) (h : Criterion y S)
    (hb : ∀ b ∈ S, b ≠ 0 → logb 2 (price X φ b) ≤ M) :
    ∃ i, logb 2 (φ.val (∑ j, y i j • X j)) ≤
      M / m + Fintype.card A * logb 2 (Fintype.card W) := by
  have boundS (b : Packet W (Fin m)) (hmem : b ∈ S) : price X φ b ≤ (2:ℝ)^M := by
    rcases (price_nonneg X φ b).eq_or_lt with hz | hp
    · rw [← hz]
      positivity
    have hn : b ≠ 0 := by
      intro he
      exact hp.ne' (he ▸ price_zero X φ (Fin m))
    exact (logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hp).mp (hb _ hmem hn)
  obtain ⟨i,hi⟩ := product_bound X φ hy hs h (by positivity : 0 ≤ (2:ℝ)^M) boundS
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (pow_pos (price_pos φ (hy i)) _) hi
  have hw : 0 < (Fintype.card W : ℝ) := by positivity
  rw [logb_mul (by positivity) (by positivity),logb_pow,logb_pow,
    logb_rpow (by norm_num) (by norm_num),Nat.cast_mul] at hl
  refine ⟨i,?_⟩
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  linarith

end SpechtRankExponents.MatrixTest
