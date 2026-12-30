module

public import SpechtRankExponents.CostFlag
public import SpechtRankExponents.FiniteCostAttain

/-! Exact compression at fixed degree. The list is chosen before the
coefficient vector and works at all real thresholds. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Module Finset
namespace SpechtRankExponents.Net
open Block

variable {Ω : Type*} [Nonempty Ω] {Φ : Ω → Point} {α : ℝ} {D : ℕ}

theorem cost_flag (Φ : Ω → Point) (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) :
    IsCostFlag (fullCost Φ α D) (costSpace Φ ha ha' hD) :=
  fun {_ _} => mem_costSpace Φ ha ha' hD

theorem cost_levels (Φ : Ω → Point) (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) :
    let s := {z | ∃ v : Fin (D+1) → ℂ, v ≠ 0 ∧ fullCost Φ α D v = z}
    s.Finite ∧ s.ncard ≤ D+1 := by
  simpa only [finrank_pi,Fintype.card_fin] using
    IsCostFlag.levels (cost_flag Φ ha ha' hD)

theorem top_fullCost (Φ : Ω → Point) (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) :
    IsGreatest {z | ∃ v : Fin (D+1) → ℂ, v ≠ 0 ∧ fullCost Φ α D v = z}
      (⨆ x, envelope (Φ x) α none 1) := by
  have hu (v : Fin (D+1) → ℂ) : fullCost Φ α D v ≤ ⨆ x, envelope (Φ x) α none 1 := by
    apply ciSup_le
    intro x
    apply (jetCost_le_top (jet_profile (Φ x) ha ha') hD (pad v)).trans
    apply le_ciSup _ x
    exact ⟨1,by rintro _ ⟨w,rfl⟩; exact (envelope_bounds _ _ _ _).2⟩
  refine ⟨?_,by rintro _ ⟨v,_,rfl⟩; exact hu v⟩
  obtain ⟨v,_,hne,hmax⟩ := IsCostFlag.maximum (cost_flag Φ ha ha' hD) ⊤ top_ne_bot
  refine ⟨v,hne,le_antisymm (hu v) (ciSup_le fun x => ?_)⟩
  by_contra! hlt
  apply pointSpace_ne_top (Φ x) ha ha' hD hlt
  apply top_unique
  intro w hw
  rw [mem_pointSpace _ ha ha' hD]
  exact or_iff_not_imp_left.mpr fun hw0 => (pointCost_le Φ ha ha' hD w x).trans (hmax w hw hw0)

variable [TopologicalSpace Ω] [CompactSpace Ω]

theorem common_maximizers (hc : Pointwise Φ) (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) :
    ∃ S : Finset Ω, S.card ≤ D+1 ∧ ∀ v : Fin (D+1) → ℂ, v ≠ 0 →
      ∃ x ∈ S, jetCost (envelope (Φ x) α) D (pad v) = fullCost Φ α D v := by
  obtain ⟨S,hS,hcov⟩ := IsCostFlag.compress (cost_flag Φ ha ha' hD)
    (fun x v => jetCost (envelope (Φ x) α) D (pad v)) (fun x => pointSpace (Φ x) ha ha' D)
    (fun x {_ _} => mem_pointSpace _ ha ha' hD)
    (fun x v => pointCost_le Φ ha ha' hD v x)
    (fun v _ => cost_attained hc ha ha' hD (pad v)) ⊤
  exact ⟨S,by simpa only [finrank_top,finrank_pi,Fintype.card_fin] using hS,
    fun v => hcov v Submodule.mem_top⟩

theorem exact_compression (hc : Pointwise Φ) (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) :
    ∃ (S : Finset Ω) (hS : S.Nonempty), S.card ≤ D+1 ∧
      ∀ c : ℕ → ℂ, (∃ i ≤ D, c i ≠ 0) →
        let f := fun x => jetCost (envelope (Φ x) α) D c
        (⨆ x, f x) = S.sup' hS f := by
  obtain ⟨S,hcard,hcov⟩ := common_maximizers hc ha ha' hD
  obtain ⟨x,hx,_⟩ := hcov 1 one_ne_zero
  refine ⟨S,⟨x,hx⟩,hcard,?_⟩
  rintro c ⟨i,hi,hne⟩ f
  have hv : (fun j : Fin (D+1) => c j) ≠ 0 :=
    fun he => hne (congrFun he ⟨i,Nat.lt_succ_of_le hi⟩)
  obtain ⟨y,hy,he⟩ := hcov _ hv
  rw [jetCost_restrict, fullCost_restrict] at he
  exact le_antisymm (he ▸ Finset.le_sup' f hy)
    (Finset.sup'_le _ _ fun z _ => le_ciSup
      (cost_bdd Φ (fun z => jet_profile (Φ z) ha ha') hD c) z)

theorem compressed_windows (hc : Pointwise Φ) (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) :
    ∃ S : Finset Ω, S.card ≤ D+1 ∧ ∀ y : ℝ, ∀ v : Fin (D+1) → ℂ,
      v ∈ costSpace Φ ha ha' hD y ↔
        ∀ x ∈ S, ∀ hy : y < envelope (Φ x) α none 1,
          let T := (jet_profile (Φ x) ha ha').eligible hy
          let l := allowedLength (envelope (Φ x) α) y D
          let k := ∑ p ∈ T, l p
          ∀ j ≤ D-k, ∑ i ∈ range (k+1), (centerProduct T l).coeff i * pad v (i+j) = 0 := by
  obtain ⟨S,hcard,hcov⟩ := common_maximizers hc ha ha' hD
  refine ⟨S,hcard,fun y v => ⟨?_,?_⟩⟩
  · intro h x _ hy
    have hx : v ∈ pointSpace (Φ x) ha ha' D y :=
      (iInf_le (fun z => pointSpace (Φ z) ha ha' D y) x) h
    rw [pointSpace,dite_eq_left hy] at hx
    exact hx
  intro h
  rw [mem_costSpace Φ ha ha' hD]
  by_cases hv : v = 0
  · exact Or.inl hv
  obtain ⟨x,hx,he⟩ := hcov v hv
  have hm : v ∈ pointSpace (Φ x) ha ha' D y := by
    rw [pointSpace]
    split
    · exact h x hx ‹_›
    exact Submodule.mem_top
  exact Or.inr (he ▸ ((mem_pointSpace _ ha ha' hD).mp hm).resolve_left hv)

end SpechtRankExponents.Net
