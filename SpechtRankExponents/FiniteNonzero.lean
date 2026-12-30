module

public import SpechtRankExponents.FiniteInverse

/-! Independence survives grouping the three legs of a tensor power. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace SpechtRankExponents
namespace MatrixTest

variable {W I J K L : Type} [Fintype W] [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem rows_dual {X : W → I → J → K → ℂ} (hX : LinearIndependent ℂ X) :
    ∃ R : W → I × J × K → ℂ, ∀ i j,
      ∑ u : I × J × K, R i u * X j u.1 u.2.1 u.2.2 = if i = j then 1 else 0 := by
  let P := Fintype.linearCombination ℂ X
  obtain ⟨Q,hQ⟩ := P.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hX.fintypeLinearCombination_injective)
  let f (u : I × J × K) (a : I) (b : J) (c : K) := if u = (a,b,c) then (1:ℂ) else 0
  refine ⟨fun i u => Q (f u) i,fun i j => ?_⟩
  have he : ∑ u : I × J × K, X j u.1 u.2.1 u.2.2 • f u = X j := by
    funext a b c
    simp [f,Finset.sum_apply,mul_ite]
  have hp : P (Pi.single j 1) = X j := by
    change ∑ k, (Pi.single j 1 : W → ℂ) k • X k = _
    simp [Pi.single_apply,ite_smul]
  have hh : Q (P (Pi.single j 1)) = Pi.single j 1 := by
    exact DFunLike.congr_fun hQ (Pi.single j 1)
  rw [hp] at hh
  conv_lhs at hh => rw [← he,map_sum]
  have h := congrFun hh i
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply] at h
  simpa only [mul_comm] using h

theorem evalArray_injective {X : W → I → J → K → ℂ} (hX : LinearIndependent ℂ X) :
    Function.Injective (evalArray (L := L) X) := by
  obtain ⟨R,hR⟩ := rows_dual hX
  let read (u : L → W) (T : (L → I) → (L → J) → (L → K) → ℂ) :=
    ∑ w : L → I × J × K, (∏ i, R (u i) (w i)) *
      T (fun i => (w i).1) (fun i => (w i).2.1) (fun i => (w i).2.2)
  have he (u : L → W) (b : Packet W L) : read u (evalArray X b) = b u := by
    unfold read
    simp_rw [evalArray_apply,mul_sum]
    rw [sum_comm]
    have hr (v : L → W) :
        (∑ w : L → I × J × K, (∏ i, R (u i) (w i)) *
          (b v * ∏ i, X (v i) (w i).1 (w i).2.1 (w i).2.2)) =
          b v * ∏ i, (if u i = v i then (1:ℂ) else 0) := by
      simp_rw [← hR]
      rw [Fintype.prod_sum,mul_sum]
      apply sum_congr rfl
      intro w _
      rw [prod_mul_distrib,mul_left_comm]
    simp_rw [hr]
    rw [sum_eq_single u]
    · simp
    · intro v _ hv
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
      rw [prod_eq_zero (mem_univ i) (by simp [Ne.symm hi]),mul_zero]
    · simp
  intro b c h
  funext u
  exact (he u b).symm.trans ((congrArg (read u) h).trans (he u c))

end MatrixTest

open MatrixTest
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {m d D : ℕ} {c : ℕ → ℂ}

theorem monomialTest_nonzero {X : Fin (d+1) → I → J → K → ℂ}
    (hX : LinearIndependent ℂ X) (hmd : m*d ≤ D) (hc : ∃ j ≤ D, c j ≠ 0) :
    ∃ q ≤ D-m*d, monomialTest X m c q ≠ 0 := by
  obtain ⟨_,⟨q,hq,rfl⟩,hne⟩ := probes_nonzero hmd hc
  refine ⟨q,hq,fun he => hne (evalArray_injective hX ?_)⟩
  rw [map_zero,← he]
  funext x y z
  rw [evalArray_apply,monomialTest]
  exact Finset.sum_bij' (fun b _ => b) (fun b _ => b)
    (by simp) (by simp) (by simp) (by simp) (fun _ _ => rfl)

end SpechtRankExponents
