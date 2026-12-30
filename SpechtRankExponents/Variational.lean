module

public import SpechtRankExponents.VariationalSizes
public import SpechtRankExponents.LimitComplete

/-! The variational formula, with a common error for all coefficients,
and the maximal normalized rank exponent. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation InvariantTensorRank.Tensor Filter Topology Real
namespace SpechtRankExponents.Net
open Block Binary

variable {α ε : ℝ} {Ω : Type*} {Φ : Ω → Point} {N t : ℕ → ℕ}
variable [TopologicalSpace Ω] [CompactSpace Ω]

theorem finite_approximation (hc : Pointwise Φ) (hd : Duality Φ)
    (ha : 0 < α) (ha' : α ≤ 1/3) (hε : 0 < ε) :
    ∃ (S : Finset Ω) (hS : S.Nonempty) (m : ℕ),
      (∀ D : ℕ, 0 < D → ∀ c : ℕ → ℂ,
        let f := fun x => jetCost (envelope (Φ x) α) D c
        S.sup' hS f ≤ ⨆ x, f x ∧ (⨆ x, f x) ≤ S.sup' hS f + ε) ∧
      (∀ n k : ℕ, m ≤ n → 3*k ≤ n → ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) →
        let f := fun x => formLog (Φ x) n k c / n
        let z := logb 2 (asymptoticRank (harmonicArray n k (k/2) c)) / n
        S.sup' hS f ≤ z ∧ z ≤ S.sup' hS f + ε) :=
  finite_maxima hc hd ha ha' (fun x => jet_profile (Φ x) ha ha') hε

theorem variational (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      ∀ r : ℝ, asymptoticRank (harmonicArray (N l) (t l) (t l/2) c) ≤ r →
        r ≤ rank (harmonicArray (N l) (t l) (t l/2) c) →
        |logb 2 r / N l - ⨆ x : Ω, jetCost (envelope (Φ x) α) (t l/2) c| < ε :=
  variational_of_limit hc hd h (fun x => point_limit (Φ x) α) hε

theorem variational_near (hc : Pointwise Φ) (hd : Duality Φ)
    (ha : 0 < α) (ha' : α ≤ 1/3) (hε : 0 < ε) :
    ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n k : ℕ, m ≤ n → 3*k ≤ n →
      |(k:ℝ) / n - α| < δ → ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) →
      ∀ r : ℝ, asymptoticRank (harmonicArray n k (k/2) c) ≤ r →
        r ≤ rank (harmonicArray n k (k/2) c) →
        |logb 2 r / n - ⨆ x : Ω, jetCost (envelope (Φ x) α) (k/2) c| < ε :=
  variational_near_of_limit hc hd ha ha' (fun x => point_limit (Φ x) α) hε

theorem rank_variational (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t)
    (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      |logb 2 (rank (harmonicArray (N l) (t l) (t l/2) c)) / N l -
        ⨆ x : Ω, jetCost (envelope (Φ x) α) (t l/2) c| < ε := by
  filter_upwards [variational hc hd h hε] with l hl c hne
  exact hl c hne _ (asymptotic_le_rank _) le_rfl

theorem border_variational (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t)
    (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      |logb 2 (borderRank (harmonicArray (N l) (t l) (t l/2) c)) / N l -
        ⨆ x : Ω, jetCost (envelope (Φ x) α) (t l/2) c| < ε := by
  filter_upwards [variational hc hd h hε] with l hl c hne
  exact hl c hne _ (asymptotic_le_border _) (by exact_mod_cast border_le_rank _)

theorem asymptotic_variational (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t)
    (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      |logb 2 (asymptoticRank (harmonicArray (N l) (t l) (t l/2) c)) / N l -
        ⨆ x : Ω, jetCost (envelope (Φ x) α) (t l/2) c| < ε := by
  filter_upwards [variational hc hd h hε] with l hl c hne
  exact hl c hne _ le_rfl (asymptotic_le_rank _)

theorem maximum_limit (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t)
    (r : ℕ → (ℕ → ℂ) → ℝ)
    (hr : ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      asymptoticRank (harmonicArray (N l) (t l) (t l/2) c) ≤ r l c ∧
        r l c ≤ rank (harmonicArray (N l) (t l) (t l/2) c)) :
    Tendsto (fun l => sSup (normalizedValues (N l) (t l) (r l))) atTop
      (𝓝 (⨆ x : Ω, envelope (Φ x) α none 1)) :=
  maximum_limit_of_fixed hc hd h (fun x => point_limit (Φ x) α)
    (fun x => h.fixed_estimate (point_limit (Φ x) α)) r hr

theorem rank_maximum_limit (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t) :
    let S := fun l => normalizedValues (N l) (t l)
      (fun c => rank (harmonicArray (N l) (t l) (t l/2) c))
    (∀ l, IsGreatest (S l) (sSup (S l))) ∧
      Tendsto (fun l => sSup (S l)) atTop (𝓝 (⨆ x : Ω, envelope (Φ x) α none 1)) := by
  intro S
  exact ⟨fun l => integer_maximum _ _ _ (fun _ => le_rfl),
    maximum_limit hc hd h
      (fun l c => rank (harmonicArray (N l) (t l) (t l/2) c)) <|
      .of_forall (fun _ _ _ => ⟨asymptotic_le_rank _,le_rfl⟩)⟩

theorem border_maximum_limit (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t) :
    let S := fun l => normalizedValues (N l) (t l)
      (fun c => borderRank (harmonicArray (N l) (t l) (t l/2) c))
    (∀ l, IsGreatest (S l) (sSup (S l))) ∧
      Tendsto (fun l => sSup (S l)) atTop (𝓝 (⨆ x : Ω, envelope (Φ x) α none 1)) := by
  intro S
  exact ⟨fun l => integer_maximum _ _ _ (fun _ => border_le_rank _),
    maximum_limit hc hd h
      (fun l c => borderRank (harmonicArray (N l) (t l) (t l/2) c)) <|
      .of_forall (fun _ _ _ => ⟨asymptotic_le_border _, by exact_mod_cast border_le_rank _⟩)⟩

theorem asymptotic_sup_limit (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t) :
    Tendsto (fun l => sSup (normalizedValues (N l) (t l)
      (fun c => asymptoticRank (harmonicArray (N l) (t l) (t l/2) c)))) atTop
      (𝓝 (⨆ x : Ω, envelope (Φ x) α none 1)) :=
  maximum_limit hc hd h
    (fun l c => asymptoticRank (harmonicArray (N l) (t l) (t l/2) c)) <|
      .of_forall (fun _ _ _ => ⟨le_rfl,asymptotic_le_rank _⟩)

end SpechtRankExponents.Net
