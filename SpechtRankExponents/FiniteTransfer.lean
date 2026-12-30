module

public import SpechtRankExponents.FiniteSignal

/-! A coefficient of high price forces a nearby coefficient in every power. -/
@[expose] public section
noncomputable section
open Finset Real SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {d m : ℕ}

namespace MatrixTest

theorem price_mask (X : Fin (d+1) → I → J → K → ℂ) (φ : Point) (m h : ℕ) :
    price X φ (mask d m h) = φ.val (powerCoefficient X m h) := by
  unfold price
  congr 1 <;> try exact Subsingleton.elim _ _
  funext x y z
  rw [evalArray_apply,powerCoefficient]
  exact Finset.sum_bij' (fun b _ => b) (fun b _ => b)
    (by simp) (by simp) (by simp) (by simp) (fun _ _ => rfl)

theorem price_probe (X : Fin (d+1) → I → J → K → ℂ) (φ : Point) (m : ℕ) (c : ℕ → ℂ)
    (q : ℕ) : price X φ (probe d m c q) = φ.val (monomialTest X m c q) := by
  unfold price
  congr 1 <;> try exact Subsingleton.elim _ _
  funext x y z
  rw [evalArray_apply,monomialTest]
  exact Finset.sum_bij' (fun b _ => b) (fun b _ => b)
    (by simp) (by simp) (by simp) (by simp) (fun _ _ => rfl)

def window (m : ℕ) (i : Fin (d+1)) :=
  (range (m*d+1)).filter fun h => m*i.val ≤ h+d ∧ h ≤ m*i.val+d

theorem mem_window (m : ℕ) (i : Fin (d+1)) : m*i.val ∈ window m i := by
  have hi := Nat.mul_le_mul_left m (Nat.le_of_lt_succ i.isLt)
  simp [window,Nat.lt_succ_of_le hi]

theorem window_criterion (m : ℕ) (i : Fin (d+1)) :
    Criterion (fun _ : Unit => Pi.single i 1) (mask d m '' (window m i : Set ℕ)) := by
  intro Γ inst v hv
  obtain ⟨ξ,hξ,hcol⟩ := signal_nonzero v i
  have hi : (series (signal ξ)).coeff i.val ≠ 0 := by rw [series_coeff]; exact hξ
  obtain ⟨h,hmd,hl,hr,hv'⟩ := coefficient_window v (val_complex_nat_unit v
    (bounded_complex v hv)) (m := m) (series_degree (signal ξ)) hi
  rw [series_coeff,power_mask] at hv'
  obtain ⟨r,hr'⟩ := test_signal_le v hv ξ (mask d m h)
  refine ⟨(),_,⟨h,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hmd),hl,hr⟩,rfl⟩,
    r,fun j => ?_⟩
  have he : row (Pi.single i 1) j = MvPolynomial.X (j,i) := by
    simp [row,Pi.single_apply,ite_mul]
  rw [he]
  exact (pow_le_pow_left₀ zero_le (hcol j) m).trans (hv'.trans hr')

end MatrixTest

open MatrixTest

/-- The order may move by at most one block degree. -/
theorem coefficient_transfer (φ : Point) (X : Fin (d+1) → I → J → K → ℂ)
    (hX : LinearIndependent ℂ X) (hm : 0 < m) (i : Fin (d+1)) :
    ∃ h : ℕ, h ≤ m*d ∧ m*i.val ≤ h+d ∧ h ≤ m*i.val+d ∧
      m * (logb 2 (φ.val (X i)) - logb 2 (d+1)) ≤
        logb 2 (φ.val (powerCoefficient X m h)) := by
  obtain ⟨h,hh,hmax⟩ := (window m i).exists_max_image
    (fun h => logb 2 (φ.val (powerCoefficient X m h))) ⟨_,mem_window m i⟩
  have hs : ∃ b ∈ mask d m '' (window m i : Set ℕ), b ≠ 0 := by
    refine ⟨_,⟨_,mem_window m i,rfl⟩,fun he => ?_⟩
    have he' := congrFun he (fun _ => i)
    simp [mask] at he'
  have he : ∑ j, (Pi.single i 1 : Fin (d+1) → ℂ) j • X j = X i := by
    simp [Pi.single_apply,ite_smul]
  obtain ⟨_,hb⟩ := product_log X φ hm (fun _ => he ▸ hX.ne_zero i) hs
    (window_criterion m i) (M := logb 2 (φ.val (powerCoefficient X m h))) (by
      rintro _ ⟨j,hj,rfl⟩ _
      rw [price_mask]
      exact hmax j hj)
  rw [he,Fintype.card_unit,Fintype.card_fin] at hb
  push_cast at hb
  obtain ⟨hd,hl,hr⟩ := mem_filter.mp hh
  refine ⟨h,by simpa using hd,hl,hr,?_⟩
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  linarith

end SpechtRankExponents
