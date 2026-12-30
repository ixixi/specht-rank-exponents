module

public import SpechtRankExponents.ProductLog
public import SpechtRankExponents.ValResidue
public import SpechtRankExponents.FiniteCoefficients

/-! Simultaneous valuation-preserving row contractions. -/
@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace SpechtRankExponents.MatrixTest
variable {A W K Γ : Type} [Fintype A] [Fintype W]
  [Field K] [Algebra ℂ K] [LinearOrderedCommGroupWithZero Γ]

/-- At most one complex multiplier can cause cancellation in any one
of finitely many sums. -/
theorem choose_multiplier (v : Valuation K Γ) (hc : ∀ a : ℂ, v (algebraMap ℂ K a) ≤ 1)
    (u z : A → K) : ∃ a : ℂ, ∀ i,
    max (v (u i)) (v (z i)) ≤ v (u i + algebraMap ℂ K a * z i) := by
  let S (i : A) := {a : ℂ | v (u i + algebraMap ℂ K a * z i) < max (v (u i)) (v (z i))}
  have hsub (i : A) : (S i).Subsingleton := by
    intro a ha b hb
    by_contra h
    have hz := v.map_sub_lt ha hb
    rw [add_sub_add_left_eq_sub,← sub_mul,← map_sub,map_mul,
      val_complex_eq_one v hc (sub_ne_zero.mpr h),one_mul] at hz
    have hu := v.map_sub_lt ha ((show v (algebraMap ℂ K a * z i) ≤ v (z i) by
      rw [map_mul]
      exact mul_le_of_le_one_left zero_le (hc a)).trans_lt hz)
    rw [add_sub_cancel_right] at hu
    exact (lt_irrefl _ (max_lt hu hz))
  obtain ⟨a,ha⟩ := (Set.finite_iUnion (fun i => (hsub i).finite)).exists_notMem
  exact ⟨a,fun i => le_of_not_gt (fun h => ha (Set.mem_iUnion.mpr ⟨i,h⟩))⟩

theorem choose_row (v : Valuation K Γ) (hc : ∀ a : ℂ, v (algebraMap ℂ K a) ≤ 1)
    (Z : A → W → K) : ∃ ξ : W → ℂ, ∀ i j,
    v (Z i j) ≤ v (∑ k, algebraMap ℂ K (ξ k) * Z i k) := by
  suffices ∀ s : Finset W, ∃ ξ : W → ℂ, ∀ i, ∀ j ∈ s,
      v (Z i j) ≤ v (∑ k, algebraMap ℂ K (ξ k) * Z i k) by
    obtain ⟨ξ,hξ⟩ := this univ
    exact ⟨ξ,fun i j => hξ i j (mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨ξ,hξ⟩ := ih
    obtain ⟨a,ha⟩ := choose_multiplier v hc (fun i => ∑ k, algebraMap ℂ K (ξ k) * Z i k)
      (fun i => Z i j)
    refine ⟨fun k => ξ k + if j = k then a else 0,fun i l hl => ?_⟩
    simp only [map_add,add_mul,apply_ite (algebraMap ℂ K),map_zero,ite_mul,zero_mul,
      sum_add_distrib,Fintype.sum_ite_eq]
    rcases mem_insert.mp hl with rfl|h
    · exact le_trans (le_max_right _ _) (ha i)
    · exact (hξ i l h).trans ((le_max_left _ _).trans (ha i))

omit [Fintype W] in
theorem bounded_complex (v : Valuation (FieldOf W) Γ) (hv : ∀ p, v (embed W p) ≤ 1) :
    ∀ a : ℂ, v (algebraMap ℂ (FieldOf W) a) ≤ 1 := by
  intro a
  rw [IsScalarTower.algebraMap_apply ℂ (Ring W) (FieldOf W)]
  exact hv _

/-- The contracted matrix row, indexed by the input columns. -/
def signal (ξ : W → ℂ) (j : W) : FieldOf W :=
  ∑ i, algebraMap ℂ (FieldOf W) (ξ i) * embed W (X (i,j))

theorem row_identity (ξ y : W → ℂ) :
    (∑ j, signal ξ j * algebraMap ℂ (FieldOf W) (y j)) =
      ∑ i, algebraMap ℂ (FieldOf W) (ξ i) * embed W (row y i) := by
  simp only [signal,row,map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [IsScalarTower.algebraMap_apply ℂ (Ring W) (FieldOf W) (y j)]
  change _ * _ * embed W (C (y j)) = _
  ring

theorem signal_nonzero (v : Valuation (FieldOf W) Γ)
    (j : W) : ∃ ξ : W → ℂ, signal ξ j ≠ 0 ∧ ∀ i,
      v (embed W (X (i,j))) ≤ v (signal ξ j) := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image
    (fun i => v (embed W (X (i,j)))) ⟨j,mem_univ j⟩
  let ξ : W → ℂ := Pi.single i 1
  have he : signal ξ j = embed W (X (i,j)) := by
    simp [ξ,signal,Pi.single_apply,ite_mul]
  refine ⟨ξ,?_,fun k => (hi k (mem_univ _)).trans_eq (congrArg v he.symm)⟩
  rw [he]
  exact (map_ne_zero_iff _ (IsFractionRing.injective (Ring W) (FieldOf W))).mpr
    (MvPolynomial.X_ne_zero _)

end SpechtRankExponents.MatrixTest
