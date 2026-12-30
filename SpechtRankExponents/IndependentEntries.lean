module

public import SpechtRankExponents.SparseCostDefs
public import SpechtRankExponents.FiniteCost

/-! Coordinate axes forced by rationally independent coefficients. -/
@[expose] public section
noncomputable section
open Finset SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents.Net
open Block

variable {D i : ℕ} {c : ℕ → ℂ}

/-- The entries in the window, with the zero entries omitted. -/
def independentEntries (D : ℕ) (c : ℕ → ℂ) : Prop :=
  LinearIndependent ℚ (fun j : ↥(coeffSupport D c) => c j)

/-- A rational linear functional that singles out one occupied entry. -/
theorem independentEntries.selector (hi : i ∈ coeffSupport D c)
    (hc : independentEntries D c) :
    ∃ f : ℂ →ₗ[ℚ] ℚ, ∀ j ≤ D, (f (c j) : ℂ) = central i j := by
  unfold independentEntries at hc
  let a : ↥(coeffSupport D c) := ⟨i,hi⟩
  obtain ⟨g,hg⟩ := hc.repr.exists_extend
  refine ⟨(Finsupp.lapply a).comp g, fun j hj => ?_⟩
  by_cases hz : c j = 0
  · have hji : j ≠ i := fun h => (mem_coeffSupport.mp hi).2 (h ▸ hz)
    simp [hz,central,hji]
  let b : ↥(coeffSupport D c) := ⟨j,mem_coeffSupport.mpr ⟨hj,hz⟩⟩
  let x : ↥(Submodule.span ℚ (Set.range (fun k : ↥(coeffSupport D c) => c k))) :=
    ⟨c j,Submodule.subset_span ⟨b,rfl⟩⟩
  have h : g (c j) = Finsupp.single b 1 :=
    (LinearMap.congr_fun hg x).trans (hc.repr_eq_single b x rfl)
  simp [h,Finsupp.single_apply,a,b,central]
  split <;> simp

/-- Applying an arbitrary rational linear functional coordinatewise
preserves the complex span of rational vectors in a subspace. -/
theorem rational_coordinate_map {ι : Type*} {U : Submodule ℂ (ι → ℂ)}
    (hU : U ≤ Submodule.span ℂ {w | w ∈ U ∧ ∀ j, ∃ q : ℚ, w j = q})
    {v : ι → ℂ} (hv : v ∈ U) (f : ℂ →ₗ[ℚ] ℚ) : (fun j => (f (v j) : ℂ)) ∈ U := by
  suffices h : ∀ a : ℂ, (fun j => (f (a * v j) : ℂ)) ∈ U by simpa using h 1
  have h := hU hv
  clear hv
  induction h using Submodule.span_induction with
  | mem w hw =>
    intro a
    convert U.smul_mem (f a : ℂ) hw.1 using 1
    ext j
    obtain ⟨q,hq⟩ := hw.2 j
    rw [Pi.smul_apply,smul_eq_mul,hq,mul_comm a,← Rat.smul_def,map_smul]
    simp [mul_comm]
  | zero =>
    intro a
    convert U.zero_mem using 1
    ext
    simp
  | add u v _ _ hu hv =>
    intro a
    convert U.add_mem (hu a) (hv a) using 1
    ext
    simp [mul_add]
  | smul b u _ hu =>
    intro a
    simpa only [Pi.smul_apply,smul_eq_mul,mul_assoc] using hu (a*b)

theorem independentEntries.axes {U : Submodule ℂ (Fin (D+1) → ℂ)}
    (hc : independentEntries D c)
    (hU : U ≤ Submodule.span ℂ {w | w ∈ U ∧ ∀ j, ∃ q : ℚ, w j = q})
    (hv : (fun j : Fin (D+1) => c j) ∈ U) (hi : i ∈ coeffSupport D c) :
    (fun j : Fin (D+1) => central i j) ∈ U := by
  obtain ⟨f,hf⟩ := hc.selector hi
  convert rational_coordinate_map hU hv f using 1
  exact funext fun j => (hf j (Nat.lt_succ_iff.mp j.isLt)).symm

theorem mem_of_axes {U : Submodule ℂ (Fin (D+1) → ℂ)}
    (h : ∀ i ∈ coeffSupport D c, (fun j : Fin (D+1) => central i j) ∈ U) :
    (fun j : Fin (D+1) => c j) ∈ U := by
  have he : (fun j : Fin (D+1) => c j) =
      ∑ i ∈ coeffSupport D c, c i • (fun j : Fin (D+1) => central i j) := by
    funext j
    rw [Finset.sum_apply]
    by_cases hz : c j = 0
    · rw [hz,eq_comm]
      apply sum_eq_zero
      intro i hi
      have hji : j.val ≠ i := fun hji => (mem_coeffSupport.mp hi).2 (hji ▸ hz)
      simp [central,hji]
    rw [sum_eq_single_of_mem j.val (mem_coeffSupport.mpr ⟨Nat.lt_succ_iff.mp j.isLt,hz⟩)]
    · simp [central]
    intro i _ hne
    simp [central,Ne.symm hne]
  rw [he]
  exact U.sum_mem fun i hi => U.smul_mem _ (h i hi)

variable {Ω : Type*} [Nonempty Ω] {Φ : Ω → Point} {α : ℝ}

/-- The full variational cost on independent entries is the maximum
over their coordinate axes, with no support-size restriction. -/
theorem independent_cost_of_span (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D)
    (hU : ∀ y : ℝ, costSpace Φ ha ha' hD y ≤ Submodule.span ℂ
      {w | w ∈ costSpace Φ ha ha' hD y ∧ ∀ j, ∃ q : ℚ, w j = q})
    (hc : independentEntries D c) (hn : ∃ i ≤ D, c i ≠ 0) :
    (⨆ x, jetCost (envelope (Φ x) α) D c) =
      occupiedMax D c (fun i => ⨆ x, jetCost (envelope (Φ x) α) D (central i)) := by
  have test (d : ℕ → ℂ) (hd : ∃ i ≤ D, d i ≠ 0) (y : ℝ) :
      (fun j : Fin (D+1) => d j) ∈ costSpace Φ ha ha' hD y ↔
        (⨆ x, jetCost (envelope (Φ x) α) D d) ≤ y := by
    obtain ⟨j,hj,h⟩ := hd
    have hne : (fun j : Fin (D+1) => d j) ≠ 0 := fun he =>
      h (congrFun he ⟨j,Nat.lt_succ_of_le hj⟩)
    rw [mem_costSpace _ ha ha' hD,or_iff_right hne,fullCost_restrict]
  refine eq_of_forall_ge_iff fun y => ?_
  rw [occupiedMax_le_iff hn,← test c hn]
  have ne (i : ℕ) (hi : i ∈ coeffSupport D c) : ∃ j ≤ D, central i j ≠ 0 :=
    ⟨i,(mem_coeffSupport.mp hi).1,by simp [central]⟩
  exact ⟨fun h i hi => (test _ (ne i hi) _).mp (hc.axes (hU y) h hi),
    fun h => mem_of_axes fun i hi => (test _ (ne i hi) _).mpr (h i hi)⟩

end SpechtRankExponents.Net
