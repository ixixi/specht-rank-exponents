module

public import SpechtRankExponents.FixedLimit
public import SpechtRankExponents.VariationalMax

/-! Uniformity in a density neighborhood, without choosing a sequence of sizes. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation InvariantTensorRank.Tensor Filter Topology Real
namespace SpechtRankExponents.Net
open Block Binary

variable {α ε : ℝ} {Ω : Type*} {Φ : Ω → Point} {N t : ℕ → ℕ}

/-- The threshold and radius are chosen before either integer parameter. -/
theorem eventually_sizes_iff (ha : 0 < α) (ha' : α ≤ 1/3) (P : ℕ → ℕ → Prop) :
    (∀ N t : ℕ → ℕ, Sizes α N t → ∀ᶠ l in atTop, P (N l) (t l)) ↔
    ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n k : ℕ, m ≤ n → 3*k ≤ n →
      |(k:ℝ) / n - α| < δ → P n k := by
  constructor
  · intro h
    by_contra! hbad
    choose A B hA hB hnear hfail using fun l : ℕ =>
      hbad l (1/((l:ℝ)+1)) (by positivity)
    have hh : Sizes α A B := by
      refine ⟨ha,ha',tendsto_atTop_mono hA tendsto_id,?_,Eventually.of_forall hB⟩
      apply Metric.tendsto_nhds.mpr
      intro δ hδ
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ] with l hl
      rw [Real.dist_eq]
      exact (hnear l).trans hl
    obtain ⟨l,hl⟩ := (h A B hh).exists
    exact hfail l hl
  rintro ⟨m,δ,hδ,h⟩ A B hh
  filter_upwards [hh.large.eventually (eventually_ge_atTop m),hh.valid,
    Metric.tendsto_nhds.mp hh.density δ hδ] with l hl hv hd
  rw [Real.dist_eq] at hd
  exact h _ _ hl hv hd

theorem fixed_near (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hp : ∀ p, PointLimit φ α p) (hε : 0 < ε) :
    ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n k : ℕ, m ≤ n → 3*k ≤ n →
      |(k:ℝ) / n - α| < δ → GridApprox φ (envelope φ α) n k ε ∧
      ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) →
        |formLog φ n k c / n - jetCost (envelope φ α) (k/2) c| < ε := by
  apply (eventually_sizes_iff ha ha' _).mp
  intro N t h
  exact (h.uniform hp hε).and (h.fixed_estimate hp ε hε)

variable [TopologicalSpace Ω] [CompactSpace Ω]

theorem variational_of_limit (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t)
    (hp : ∀ x p, PointLimit (Φ x) α p) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      ∀ r : ℝ, asymptoticRank (harmonicArray (N l) (t l) (t l/2) c) ≤ r →
        r ≤ rank (harmonicArray (N l) (t l) (t l/2) c) →
        |logb 2 r / N l - ⨆ x : Ω, jetCost (envelope (Φ x) α) (t l/2) c| < ε :=
  transfer hc hd h (fun x => profile h.pos h.stable (hp x))
    (fun x => h.fixed_estimate (hp x)) hε

theorem variational_near_of_limit (hc : Pointwise Φ) (hd : Duality Φ)
    (ha : 0 < α) (ha' : α ≤ 1/3) (hp : ∀ x p, PointLimit (Φ x) α p) (hε : 0 < ε) :
    ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n k : ℕ, m ≤ n → 3*k ≤ n →
      |(k:ℝ) / n - α| < δ → ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) →
      ∀ r : ℝ, asymptoticRank (harmonicArray n k (k/2) c) ≤ r →
        r ≤ rank (harmonicArray n k (k/2) c) →
        |logb 2 r / n - ⨆ x : Ω, jetCost (envelope (Φ x) α) (k/2) c| < ε := by
  apply (eventually_sizes_iff ha ha' _).mp
  exact fun _ _ h => variational_of_limit hc hd h hp hε

end SpechtRankExponents.Net
