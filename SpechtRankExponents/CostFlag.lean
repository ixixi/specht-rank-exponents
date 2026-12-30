module

public import SpechtRankExponents.FiniteCost

/-! A finite-dimensional space filtered by the weak sublevels of a cost.
No constraint is imposed on the numerical value at zero. -/
@[expose] public section
noncomputable section
open Module
namespace SpechtRankExponents

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def IsCostFlag (F : V → ℝ) (U : ℝ → Submodule ℂ V) : Prop :=
  ∀ {y : ℝ} {v : V}, v ∈ U y ↔ v = 0 ∨ F v ≤ y

namespace IsCostFlag
variable {F : V → ℝ} {U : ℝ → Submodule ℂ V}

theorem monotone (h : IsCostFlag F U) : Monotone U := by
  intro y z hyz v hv
  exact h.mpr ((h.mp hv).imp_right (fun hle => hle.trans hyz))

/-- A strict sublevel is the union of smaller weak sublevels. -/
def strictSpace (h : IsCostFlag F U) (y : ℝ) : Submodule ℂ V where
  carrier := {v | ∃ z < y, v ∈ U z}
  zero_mem' := ⟨y-1,sub_lt_self _ one_pos,(U _).zero_mem⟩
  add_mem' := by
    rintro v w ⟨s,hs,hv⟩ ⟨t,ht,hw⟩
    exact ⟨max s t,max_lt hs ht,(U _).add_mem
      (h.monotone (le_max_left _ _) hv) (h.monotone (le_max_right _ _) hw)⟩
  smul_mem' := by
    rintro a v ⟨s,hs,hv⟩
    exact ⟨s,hs,(U _).smul_mem a hv⟩

theorem mem_strictSpace (h : IsCostFlag F U) {y : ℝ} {v : V} :
    v ∈ h.strictSpace y ↔ v = 0 ∨ F v < y := by
  constructor
  · rintro ⟨s,hs,hv⟩
    exact (h.mp hv).imp_right (fun hle => hle.trans_lt hs)
  rintro (rfl|hlt)
  · exact (h.strictSpace y).zero_mem
  exact ⟨F v,hlt,h.mpr (Or.inr le_rfl)⟩

variable [FiniteDimensional ℂ V]

/-- Realized costs inject into the positive dimensions of their sublevels. -/
theorem levels (h : IsCostFlag F U) :
    let s := {z | ∃ v : V, v ≠ 0 ∧ F v = z}
    s.Finite ∧ s.ncard ≤ finrank ℂ V := by
  let s := {z | ∃ v : V, v ≠ 0 ∧ F v = z}
  let d := fun y => finrank ℂ (U y)
  have hm : Set.MapsTo d s (Set.Icc 1 (finrank ℂ V)) := by
    rintro _ ⟨v,hv,rfl⟩
    have hn : U (F v) ≠ ⊥ :=
      (U _).ne_bot_iff.mpr ⟨v,h.mpr (Or.inr le_rfl),hv⟩
    exact ⟨Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hn),(U _).finrank_le⟩
  have hs : StrictMonoOn d s := by
    rintro y _ _ ⟨v,hv,rfl⟩ hlt
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge (h.monotone hlt.le) fun hle => ?_
    exact hlt.not_ge ((h.mp (hle (h.mpr (Or.inr le_rfl) : v ∈ U (F v)))).resolve_left hv)
  refine ⟨Set.Finite.of_injOn hm hs.injOn (Set.finite_Icc _ _),?_⟩
  have hc := Set.ncard_le_ncard_of_injOn d hm hs.injOn
  rw [← Finset.coe_Icc,Set.ncard_coe_finset,Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact hc

theorem maximum (h : IsCostFlag F U) (W : Submodule ℂ V) (hW : W ≠ ⊥) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ w ∈ W, w ≠ 0 → F w ≤ F v := by
  let s := {z | ∃ v ∈ W, v ≠ 0 ∧ F v = z}
  have hs : s.Finite := h.levels.1.subset (by
    rintro _ ⟨v,_,hv,rfl⟩
    exact ⟨v,hv,rfl⟩)
  obtain ⟨u,hu,hu0⟩ := W.ne_bot_iff.mp hW
  obtain ⟨⟨v,hv,hv0,hF⟩,hmax⟩ := hs.isCompact.isGreatest_sSup ⟨F u,u,hu,hu0,rfl⟩
  exact ⟨v,hv,hv0,fun w hw hw0 => hF.symm ▸ (hmax (show F w ∈ s from ⟨w,hw,hw0,rfl⟩))⟩

/-- Choose a maximizing point for one vector in the highest remaining
layer. Its strict sublevel cuts down the dimension and the same point
realizes every vector removed by that cut. -/
theorem compress (h : IsCostFlag F U) {Ω : Type*}
    (f : Ω → V → ℝ) (A : Ω → ℝ → Submodule ℂ V)
    (ha : ∀ x, IsCostFlag (f x) (A x))
    (hle : ∀ x v, f x v ≤ F v)
    (he : ∀ v, v ≠ 0 → ∃ x, f x v = F v) (W : Submodule ℂ V) :
    ∃ S : Finset Ω, S.card ≤ finrank ℂ W ∧
      ∀ v ∈ W, v ≠ 0 → ∃ x ∈ S, f x v = F v := by
  classical
  suffices ∀ n : ℕ, ∀ W : Submodule ℂ V, finrank ℂ W ≤ n →
      ∃ S : Finset Ω, S.card ≤ n ∧ ∀ v ∈ W, v ≠ 0 → ∃ x ∈ S, f x v = F v from
    this _ W le_rfl
  intro n
  induction n with
  | zero =>
    intro W hw
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hw)]
    exact ⟨∅,le_rfl,fun _ hv hv0 => (hv0 (by simpa using hv)).elim⟩
  | succ n ih =>
    intro W hw
    by_cases hW : W = ⊥
    · subst W
      exact ⟨∅,Nat.zero_le _,fun _ hv hv0 => (hv0 (by simpa using hv)).elim⟩
    obtain ⟨v,hv,hv0,hmax⟩ := h.maximum W hW
    obtain ⟨x,hx⟩ := he v hv0
    let B := (@ha x).strictSpace (F v)
    have hlt : W ⊓ B < W := by
      refine lt_of_le_not_ge inf_le_left fun h' => ?_
      exact (lt_irrefl _ (((@ha x).mem_strictSpace.mp (Submodule.mem_inf.mp (h' hv)).2
        ).resolve_left hv0 |>.trans_le hx.ge))
    obtain ⟨S,hS,hcov⟩ := ih (W ⊓ B)
      (Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le hw))
    refine ⟨insert x S,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ hS),?_⟩
    intro w hmem hne
    by_cases hlow : f x w < F v
    · obtain ⟨z,hz,heq⟩ := hcov w ⟨hmem,(@ha x).mem_strictSpace.mpr (Or.inr hlow)⟩ hne
      exact ⟨z,Finset.mem_insert_of_mem hz,heq⟩
    exact ⟨x,Finset.mem_insert_self _ _,le_antisymm (hle x w)
      ((hmax w hmem hne).trans (le_of_not_gt hlow))⟩

end IsCostFlag
end SpechtRankExponents
