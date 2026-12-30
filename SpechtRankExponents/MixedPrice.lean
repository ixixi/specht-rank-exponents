module

public import SpechtRankExponents.FiniteTransfer
public import SpechtRankExponents.MixedWindow

/-! A single row detects the product of possibly different coefficients. -/
@[expose] public section
noncomputable section
open Finset Real SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {d m : ℕ}

namespace MatrixTest

theorem price_pureWord {W L : Type} [Fintype W] [Fintype L]
    (X : W → I → J → K → ℂ) (φ : Point) (i : L → W) :
    price X φ (pureWord i) = ∏ j, φ.val (X (i j)) := by
  unfold price
  rw [← prod_val φ (fun j => X (i j))]
  congr 1
  funext x y z
  exact test_pureWord (RingHom.id ℂ) (fun j w => X w (x j) (y j) (z j)) i

def orderWindow (i : Fin m → Fin (d+1)) :=
  (range (m*d+1)).filter fun h => (∑ j, (i j).val) ≤ h+d ∧ h ≤ (∑ j, (i j).val)+d

theorem mem_orderWindow (i : Fin m → Fin (d+1)) :
    (∑ j, (i j).val) ∈ orderWindow i := by
  have ht : ∑ j, (i j).val ≤ m*d := by
    simpa using sum_le_sum (s := univ) (f := fun j => (i j).val)
      (g := fun _ => d) (fun j _ => Nat.le_of_lt_succ (i j).isLt)
  simp [orderWindow,Nat.lt_succ_of_le ht]

/-- A word is dominated in the generic matrix test by the masks in its
degree window. The row may depend on the valuation, but is common to all positions. -/
theorem mixed_dominated (hm : 0 < m) (i r : Fin m → Fin (d+1)) :
    Dominated (coord (pureWord i) r) (coordinateSet (mask d m '' (orderWindow i : Set ℕ))) := by
  intro Γ inst v hv
  let W := Fin (d+1)
  obtain ⟨ξ,hξ⟩ := choose_row v (bounded_complex v hv)
    (fun j k : W => embed W (MvPolynomial.X (k,j)))
  have hcol (j k : W) : v (embed W (MvPolynomial.X (k,j))) ≤ v (signal ξ j) := hξ j k
  have hi (j : Fin m) : (series (signal ξ)).coeff (i j).val ≠ 0 := by
    rw [series_coeff]
    have hn : embed W (MvPolynomial.X (i j,i j)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Ring W) (FieldOf W))).mpr
        (MvPolynomial.X_ne_zero _)
    exact v.pos_iff.mp ((v.pos_iff.mpr hn).trans_le (hcol _ _))
  obtain ⟨h,hmd,hl,hu,hv'⟩ := mixed_coefficient_window v
    (val_complex_nat_unit v (bounded_complex v hv)) (series_degree (signal ξ))
    hm (fun j => (i j).val) hi
  simp only [series_coeff,power_mask] at hv'
  obtain ⟨u,hu'⟩ := test_signal_le v hv ξ (mask d m h)
  have hh : h ∈ orderWindow i := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hmd),hl,hu⟩
  refine ⟨_,⟨_,⟨h,hh,rfl⟩,u,rfl⟩,?_⟩
  rw [coord_pureWord,map_prod,map_prod]
  exact (prod_le_prod fun j _ => hcol (i j) (r j)).trans (hv'.trans hu')

end MatrixTest

open MatrixTest

/-- The spectral window inequality for an arbitrary word. It suffices that
the selected tensors are nonzero. The witness maximizes the unlogged price. -/
theorem mixed_coefficient_transfer (φ : Point) (X : Fin (d+1) → I → J → K → ℂ)
    (hm : 0 < m) (i : Fin m → Fin (d+1)) (hX : ∀ j, X (i j) ≠ 0) :
    ∃ h : ℕ, h ≤ m*d ∧ (∑ j, (i j).val) ≤ h+d ∧ h ≤ (∑ j, (i j).val)+d ∧
      0 < φ.val (powerCoefficient X m h) ∧
      (∀ k ∈ orderWindow i, φ.val (powerCoefficient X m k) ≤ φ.val (powerCoefficient X m h)) ∧
      (∑ j, logb 2 (φ.val (X (i j)))) - m * logb 2 (d+1) ≤
        logb 2 (φ.val (powerCoefficient X m h)) := by
  obtain ⟨h,hh,hmax⟩ := (orderWindow i).exists_max_image
    (fun h => φ.val (powerCoefficient X m h)) ⟨_,mem_orderWindow i⟩
  have hs : ∃ b ∈ mask d m '' (orderWindow i : Set ℕ), b ≠ 0 := by
    refine ⟨_,⟨_,mem_orderWindow i,rfl⟩,fun he => ?_⟩
    have he' := congrFun he i
    simp [mask] at he'
  have hb := MatrixTest.bound X φ hs (mixed_dominated hm i)
    (φ.nonneg (powerCoefficient X m h)) (by
      rintro _ ⟨j,hj,rfl⟩
      rw [price_mask]
      exact hmax j hj)
  rw [price_pureWord,Fintype.card_fin,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hb
  have hp : 0 < ∏ j, φ.val (X (i j)) := prod_pos fun j _ => price_pos φ (hX j)
  have hv : 0 < φ.val (powerCoefficient X m h) :=
    pos_of_mul_pos_right (hp.trans_le hb) (by positivity)
  obtain ⟨hd,hl,hu⟩ := mem_filter.mp hh
  refine ⟨h,by simpa using hd,hl,hu,hv,hmax,?_⟩
  have hlog := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hp hb
  rw [logb_prod _ _ (fun j _ => (price_pos φ (hX j)).ne'),
    logb_mul (by positivity) hv.ne',logb_pow] at hlog
  exact sub_le_iff_le_add'.mpr hlog

end SpechtRankExponents
