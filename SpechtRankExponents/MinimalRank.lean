module

public import SpechtRankExponents.MinimalFresh
public import SpechtRankExponents.GrowthFamily
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! From a direct sum of auxiliary multiples to a lower bound on the
dimension of the homogeneous piece of the original ideal. -/
@[expose] public section
noncomputable section
open Polynomial Finset Module
open scoped Classical

namespace SpechtRankExponents
variable {ι : Type*} {J S : Finset ι} {k b a : ι → ℕ} {A F : ι → ℂ[X]}
  {D h d : ℕ}

/-- Transfer a lower bound from a direct sum on a selected set to the
full family. Every index in the source has strictly positive allocation. -/
theorem generated_rank_of_direct (hS : S ⊆ J)
    (hk : ∀ i ∈ J, (A i).natDegree ≤ k i ∧ k i ≤ D)
    (hF : ∀ i ∈ S, F i ≠ 0 ∧ FormDvd (k i) (A i) (b i) (F i) ∧
       b i ≤ D ∧ D + 1 = b i + a i)
    (hdirect : ∀ Y : ι → ℂ[X], (∀ i ∈ S, FormDvd (b i) (F i) D (Y i)) →
      (∑ i ∈ S, Y i) = 0 → ∀ i ∈ S, Y i = 0) :
    ∑ i ∈ S, a i ≤ finrank ℂ (generated J k A D) := by
  let V := ∀ i : S, ↥(degreeLT ℂ (a i))
  let Y : V → ι → ℂ[X] := fun x i => if hi : i ∈ S then F i * (x ⟨i, hi⟩).val else 0
  have hY (x : V) (i : ι) (hi : i ∈ S) : FormDvd (b i) (F i) D (Y x i) := by
    obtain ⟨_, _, hb, hsum⟩ := hF i hi
    refine ⟨hb, (x ⟨i, hi⟩).val, ?_, by simp [Y, hi]⟩
    have hx := (x ⟨i, hi⟩).property
    rw [natDegree_le_iff_degree_le, ← mem_degreeLE, ← degreeLT_succ_eq_degreeLE]
    exact (show degreeLT ℂ (a i) ≤ degreeLT ℂ (D - b i + 1) from
      le_of_eq (congrArg _ (by omega))) hx
  let L : V →ₗ[ℂ] ℂ[X] :=
    { toFun := fun x => ∑ i ∈ S, Y x i
      map_add' := by
        intro x y
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        simp only [Y, dite_eq_left hi]
        exact mul_add _ _ _
      map_smul' := by
        intro t x
        simp only [RingHom.id_apply, smul_sum]
        apply sum_congr rfl
        intro i hi
        simp only [Y, dite_eq_left hi]
        exact mul_smul_comm _ _ _ }
  have hmem (x : V) : L x ∈ generated J k A D := by
    apply Submodule.sum_mem
    intro i hi
    obtain ⟨_, q, hq, he⟩ := (hF i hi).2.1.trans (hY x i hi)
    rw [he]
    exact mem_generated_of_mul (hS hi) hq
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    have h := hdirect (Y x) (hY x) hx
    funext i
    apply Subtype.ext
    have hi := h i i.property
    rw [show Y x i = F i * (x i).val by simp [Y, i.property]] at hi
    exact (mul_eq_zero.mp hi).resolve_left (hF i i.property).1
  have := growth_finite_degreeLE ℂ D
  have : Module.Finite ℂ (generated J k A D) :=
    Module.Finite.of_injective (Submodule.inclusion (generated_le_degreeLE hk))
      (Submodule.inclusion_injective _)
  have hle : finrank ℂ V ≤ finrank ℂ (generated J k A D) :=
    LinearMap.finrank_le_finrank_of_injective (f := L.codRestrict _ hmem)
      (fun _ _ he => hinj (congrArg Subtype.val he))
  have hdim (n : ℕ) : finrank ℂ (degreeLT ℂ n) = n := by
    rw [finrank_eq_card_basis (degreeLT.basis ℂ n), Fintype.card_fin]
  unfold V at hle
  rw [finrank_pi_fintype] at hle
  simp only [hdim, sum_coe_sort] at hle
  exact hle

end SpechtRankExponents
