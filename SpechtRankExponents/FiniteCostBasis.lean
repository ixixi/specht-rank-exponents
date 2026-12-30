module

public import SpechtRankExponents.FiniteCostCompression
public import SpechtRankExponents.CostFlagBasis

/-! Ordered weights and their largest value. The predicate can be used
for rational coordinates once the sublevels have been descended. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Module
namespace SpechtRankExponents.Net
open Block

variable {Ω : Type*} [Nonempty Ω] {α : ℝ} {D : ℕ}

theorem weighted_basis (Φ : Ω → Point) (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D)
    (P : (Fin (D+1) → ℂ) → Prop) (hp : ∀ y, costSpace Φ ha ha' hD y ≤
      Submodule.span ℂ {v | v ∈ costSpace Φ ha ha' hD y ∧ P v}) :
    ∃ B : Basis (Fin (D+1)) ℂ (Fin (D+1) → ℂ), (∀ i, P (B i)) ∧
      Monotone (fun i => fullCost Φ α D (B i)) ∧
      fullCost Φ α D (B (Fin.last D)) = (⨆ x, envelope (Φ x) α none 1) ∧
      ∀ v, v ≠ 0 → IsGreatest {z | ∃ i, B.repr v i ≠ 0 ∧ fullCost Φ α D (B i) = z}
        (fullCost Φ α D v) := by
  obtain ⟨B,hB,hm,hform⟩ := IsCostFlag.adapted_basis (cost_flag Φ ha ha' hD) hp
    (n := D+1) (by rw [finrank_pi,Fintype.card_fin])
  refine ⟨B,hB,hm,?_,hform⟩
  obtain ⟨⟨v,hv,he⟩,hub⟩ := top_fullCost Φ ha ha' hD
  obtain ⟨i,_,hi⟩ := (hform v hv).1
  exact le_antisymm (hub ⟨B (Fin.last D),B.ne_zero _,rfl⟩)
    ((hi.trans he).ge.trans (hm (Fin.le_last i)))

/-- With no descent requirement, any nonempty family of points admits an
adapted basis, even without a topology or any duality property. -/
theorem ordered_basis (Φ : Ω → Point) (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) :
    ∃ B : Basis (Fin (D+1)) ℂ (Fin (D+1) → ℂ),
      Monotone (fun i => fullCost Φ α D (B i)) ∧
      fullCost Φ α D (B (Fin.last D)) = (⨆ x, envelope (Φ x) α none 1) ∧
      ∀ v, v ≠ 0 → IsGreatest {z | ∃ i, B.repr v i ≠ 0 ∧ fullCost Φ α D (B i) = z}
        (fullCost Φ α D v) := by
  obtain ⟨B,_,h⟩ := weighted_basis Φ ha ha' hD (fun _ => True)
    (fun _ _ hv => Submodule.subset_span ⟨hv,trivial⟩)
  exact ⟨B,h⟩

end SpechtRankExponents.Net
