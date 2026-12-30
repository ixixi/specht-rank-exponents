module
public import SpechtRankExponents.CommonRank
public import SpechtRankExponents.VariationalSizes

/-! The sequential formulation supplies one size cutoff and one density
neighbourhood that work for all the coefficient vectors simultaneously. -/
@[expose] public section
noncomputable section
open Filter Topology Real Finset SpechtRankSeparation
open scoped Classical
namespace SpechtRankExponents
open Block

variable {α z : ℝ} {A : ℕ → ℕ → (ℕ → ℂ) → ℝ}

theorem CommonAcrossSizes.cutoff (h : CommonAcrossSizes α A z)
    (ha : 0 < α) (ha' : α ≤ 1/3) :
    ∃ (S : Finset P1) (l : ℕ → P1 → ℕ) (η : ℝ), 0 < η ∧
      (∀ D, (↑(∑ p ∈ S, l D p) : ℝ) ≤ (1-η) * D) ∧
      ∃ m : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ n k : ℕ, m ≤ n → 3*k ≤ n →
        |(k:ℝ)/n-α| < ε → ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) → A n k c ≤ z →
          T n k (k/2) c ∈ Submodule.span ℂ (Set.range (spechtJets n k S (l (k/2)))) := by
  obtain ⟨S,l,η,hη,hl,he⟩ := h
  exact ⟨S,l,η,hη,hl,(Net.eventually_sizes_iff ha ha' _).mp (fun _ _ => he)⟩

end SpechtRankExponents
