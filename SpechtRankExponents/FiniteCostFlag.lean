module

public import SpechtRankExponents.FiniteCostEquations
public import SpechtRankExponents.FiniteCostTests

/-! Joint witnesses for the two descriptions of the finite variational cost. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Module Finset
namespace SpechtRankExponents.Net
open Block

variable {Ω : Type*} [Nonempty Ω] {Φ : Ω → Point} {α : ℝ} {D : ℕ}

/-- The vectors at or below each threshold span that entire sublevel. -/
theorem costSpace_span (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D)
    (B : Basis (Fin (D+1)) ℂ (Fin (D+1) → ℂ))
    (hf : ∀ v, v ≠ 0 → IsGreatest {z | ∃ i, B.repr v i ≠ 0 ∧ fullCost Φ α D (B i) = z}
      (fullCost Φ α D v)) (y : ℝ) :
    costSpace Φ ha ha' hD y = Submodule.span ℂ (B '' {i | fullCost Φ α D (B i) ≤ y}) := by
  apply le_antisymm
  · intro v hv
    rcases (mem_costSpace _ ha ha' hD).mp hv with rfl | hle
    · exact Submodule.zero_mem _
    by_cases hn : v = 0
    · exact hn.symm ▸ Submodule.zero_mem _
    apply B.mem_span_image.mpr
    intro i hi
    exact ((hf v hn).2 ⟨i,Finsupp.mem_support_iff.mp hi,rfl⟩).trans hle
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact (mem_costSpace _ ha ha' hD).mpr (Or.inr hi)

/-- All witnesses are fixed before either the coefficient vector or the
threshold is given. The selected point spaces are explicit window kernels
below their respective top values and are the whole space otherwise. -/
theorem finite_weighted_flag [TopologicalSpace Ω] [CompactSpace Ω]
    (hc : Pointwise Φ) (hg : ConjugationClosed Φ) (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) :
    ∃ (S : Finset Ω) (hS : S.Nonempty)
      (B : Basis (Fin (D+1)) ℂ (Fin (D+1) → ℂ)) (A : Fin (D+1) → Fin (D+1) → ℚ),
      let w := fun i => fullCost Φ α D (B i)
      S.card ≤ D+1 ∧ (∀ i j, ∃ q : ℚ, B i j = q) ∧ Monotone w ∧
      w (Fin.last D) = (⨆ x, envelope (Φ x) α none 1) ∧
      (∀ v i, B.repr v i = ∑ j, (A i j : ℂ) * v j) ∧
      (∀ v, v ≠ 0 →
        fullCost Φ α D v = S.sup' hS (fun x => jetCost (envelope (Φ x) α) D (pad v)) ∧
        IsGreatest {z | ∃ i, B.repr v i ≠ 0 ∧ w i = z} (fullCost Φ α D v)) ∧
      ∀ y, costSpace Φ ha ha' hD y = Submodule.span ℂ (B '' {i | w i ≤ y}) ∧
        ∀ v, (v ∈ costSpace Φ ha ha' hD y ↔ ∀ i, y < w i → ∑ j, (A i j : ℂ) * v j = 0) ∧
          (v ∈ costSpace Φ ha ha' hD y ↔ ∀ x ∈ S, v ∈ pointSpace (Φ x) ha ha' D y) := by
  obtain ⟨S,hcard,hcov⟩ := common_maximizers hc ha ha' hD
  obtain ⟨x,hx,_⟩ := hcov 1 one_ne_zero
  have hS : S.Nonempty := ⟨x,hx⟩
  obtain ⟨B,A,hB,hm,ht,hf,hA,he⟩ := rational_cost_rows hg ha ha' hD
  refine ⟨S,hS,B,A,hcard,hB,hm,ht,hA,?_,?_⟩
  · intro v hv
    obtain ⟨z,hz,heq⟩ := hcov v hv
    exact ⟨le_antisymm (heq.ge.trans (Finset.le_sup' (fun u => jetCost (envelope (Φ u) α) D (pad v)) hz))
      (Finset.sup'_le _ _ fun u _ => pointCost_le Φ ha ha' hD v u),hf v hv⟩
  intro y
  refine ⟨costSpace_span ha ha' hD B hf y,fun v => ⟨he y v,?_,?_⟩⟩
  · exact fun h z _ => (iInf_le (fun t => pointSpace (Φ t) ha ha' D y) z) h
  intro h
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨z,hz,heq⟩ := hcov v hv
  rw [mem_costSpace _ ha ha' hD,← heq]
  exact (mem_pointSpace _ ha ha' hD).mp (h z hz)

end SpechtRankExponents.Net
