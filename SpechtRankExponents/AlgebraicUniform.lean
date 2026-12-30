module

public import SpechtRankExponents.AlgebraicRank
public import SpechtRankExponents.AlgebraicCost
public import SpechtRankExponents.TruncUniform
public import SpechtRankExponents.Common

/-! Uniform approximation using only algebraic centres after taking
the supremum over the spectrum. -/
@[expose] public section
noncomputable section
open Finset Filter Real SpechtRankSeparation InvariantTensorRank.Tensor
open scoped Classical

namespace SpechtRankExponents
variable {Ω : Type*} {ε : ℝ}

/-- The input-dependent threshold can be chosen from a fixed finite grid. -/
theorem JetProfile.algebraic_grid {b : P1 → ℝ → ℝ} {g : ℝ} (hb : JetProfile b g)
    (hs : ∀ y, ∀ hy : y < g, (∑ p ∈ hb.eligible hy, jetShare b y p) < 1)
    (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ D, c i ≠ 0) → ∀ x : ℝ, 0 ≤ x →
      (∀ σ : AlgAut, jetCost b D (σ ∘ c) ≤ x + ε) → jetAlgCost b g D c ≤ x + 2*ε := by
  let y (m : ℕ) := ((m : ℝ) + 2) * ε
  let S := (range (⌊g / ε⌋₊ + 1)).filter (fun m => y m < g)
  have hall : ∀ᶠ D : ℕ in atTop, ∀ m ∈ S, 0 < D → ∀ c : ℕ → ℂ, (∃ i ≤ D, c i ≠ 0) →
      (∀ σ : AlgAut, jetCost b D (σ ∘ c) ≤ y m) → jetAlgCost b g D c ≤ y m := by
    apply (eventually_all_finset S).mpr
    intro m hm
    have hy : y m < g := (mem_filter.mp hm).2
    exact eventually_atTop.2 (hb.algebraic_cost_test hy (hs _ hy))
  filter_upwards [hall, eventually_gt_atTop 0] with D h hD c hc x hx he
  by_cases hg : g ≤ x + 2*ε
  · exact (jetAlgCost_le_top hb hD c).trans hg
  let m := ⌊x / ε⌋₊
  have hlo := (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg hx hε.le))
  have hhi := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one (x / ε))
  have hy₁ : x + ε ≤ y m := by unfold y m; linarith
  have hy₂ : y m ≤ x + 2*ε := by unfold y m; linarith
  have hm : m ∈ S := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), by linarith⟩
    exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hε.le)
  exact (h m hm hD c hc fun σ => (he σ).trans hy₁).trans hy₂

namespace Binary

/-- Normalized logarithm of ordinary rank in the chosen harmonic basis. -/
def rankRate (N t : ℕ) (c : ℕ → ℂ) : ℝ :=
  logb 2 (rank (harmonicArray N t (t/2) c)) / N

theorem rankRate_conjugate (σ : AlgAut) (N t : ℕ) (c : ℕ → ℂ) :
    rankRate N t (σ ∘ c) = rankRate N t c := by
  unfold rankRate
  exact congrArg (fun r : ℕ => logb 2 (r : ℝ) / N) (rank_harmonic_conjugate σ.toRingEquiv N t (t/2) c)

theorem rankRate_nonneg (N t : ℕ) (c : ℕ → ℂ) : 0 ≤ rankRate N t c := by
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  by_cases h : rank (harmonicArray N t (t/2) c) = 0
  · rw [h,Nat.cast_zero,logb_zero]
  exact logb_nonneg (by norm_num) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

end Binary

namespace JetEnvelope
variable {b : Ω → P1 → ℝ → ℝ} {g : Ω → ℝ} {N t : ℕ → ℕ}

theorem alg_cost_le_sup (hb : JetEnvelope b g) {D : ℕ} (hD : 0 < D)
    (c : ℕ → ℂ) (ψ : Ω) :
    jetAlgCost (b ψ) (g ψ) D c ≤ ⨆ φ, jetAlgCost (b φ) (g φ) D c := by
  refine le_ciSup (f := fun φ => jetAlgCost (b φ) (g φ) D c) ?_ ψ
  obtain ⟨M, hM⟩ := hb.bounded
  refine ⟨M, ?_⟩
  rintro _ ⟨φ, rfl⟩
  exact (jetAlgCost_le_top (hb.profile φ) hD c).trans (hM (Set.mem_range_self φ))

variable [Nonempty Ω]

theorem algebraic_uniform (hb : JetEnvelope b g)
    (hd : Tendsto (fun n => t n / 2) atTop atTop)
    (hv : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop,
      VariationalError b (t n/2) (Binary.rankRate (N n) (t n)) e)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t n/2, c i ≠ 0) →
      |Binary.rankRate (N n) (t n) c - ⨆ φ, jetAlgCost (b φ) (g φ) (t n/2) c| < ε := by
  let e := ε/4
  have he : 0 < e := by unfold e; positivity
  obtain ⟨S,hS⟩ := hb.net e he
  have hall : ∀ᶠ D : ℕ in atTop, ∀ φ ∈ S, ∀ c : ℕ → ℂ, (∃ i ≤ D, c i ≠ 0) →
      ∀ x : ℝ, 0 ≤ x → (∀ σ : AlgAut, jetCost (b φ) D (σ ∘ c) ≤ x + e) →
        jetAlgCost (b φ) (g φ) D c ≤ x + 2*e :=
    (eventually_all_finset S).mpr fun φ _ => (hb.profile φ).algebraic_grid (hb.shares φ) he
  filter_upwards [hv e he, hd.eventually hall, hd.eventually (eventually_gt_atTop 0)]
    with n hh hi hD c hc
  let x := Binary.rankRate (N n) (t n) c
  have hu : (⨆ φ, jetAlgCost (b φ) (g φ) (t n/2) c) ≤ x + 3*e := by
    apply ciSup_le
    intro ψ
    obtain ⟨φ,hφ,h⟩ := hS ψ
    have hi' := hi φ hφ c hc x (Binary.rankRate_nonneg _ _ _)
    have ha : jetAlgCost (b φ) (g φ) (t n/2) c ≤ x + 2*e := by
      apply hi'
      intro σ
      have hlow := (abs_lt.mp (hh _ (conjugate_nonzero σ hc))).1
      rw [Binary.rankRate_conjugate] at hlow
      refine (hb.cost_le_sup hD (σ ∘ c) φ).trans ?_
      unfold x
      linarith
    exact (jetAlgCost_le_add (hb.profile ψ) (hb.profile φ) h hD c).trans (by linarith)
  have hl : (⨆ φ, jetCost (b φ) (t n/2) c) ≤ ⨆ φ, jetAlgCost (b φ) (g φ) (t n/2) c :=
    ciSup_le fun φ => (jetCost_le_jetAlgCost (hb.profile φ) hD c).trans (hb.alg_cost_le_sup hD c φ)
  have hhigh := (abs_lt.mp (hh c hc)).2
  unfold x e at *
  rw [abs_lt]
  constructor <;> linarith

end JetEnvelope
end SpechtRankExponents
