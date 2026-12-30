module

public import SpechtRankExponents.SparseLimitCost
public import SpechtRankExponents.TruncPrefix

/-! A common statement for ranks and fixed spectral values. The comparison
uses the logarithm of the actual maximum over the occupied coordinates. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Filter Topology Real

namespace SpechtRankExponents
open Block

variable {D i : ℕ} {c : ℕ → ℂ} {n k : ℕ}

theorem coeffSupport_central (hi : i ≤ D) : coeffSupport D (central i) = {i} := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [mem_coeffSupport,central,hi]
  simp [mem_coeffSupport,central,hj]

theorem occupiedMax_central (hi : i ≤ D) (v : ℕ → ℝ) :
    occupiedMax D (central i) v = v i := by
  obtain ⟨j,hj,h⟩ := occupiedMax_realized
    (show ∃ j ≤ D, central i j ≠ 0 from ⟨i,hi,by simp [central]⟩) v
  rw [coeffSupport_central hi,Finset.mem_singleton] at hj
  rwa [hj] at h

theorem occupiedMax_log (hc : ∃ i ≤ D, c i ≠ 0) (v : ℕ → ℝ)
    (hv : ∀ i ∈ coeffSupport D c, 0 < v i) (n : ℕ) :
    occupiedMax D c (fun i => logb 2 (v i) / n) = logb 2 (occupiedMax D c v) / n := by
  refine le_antisymm ((occupiedMax_le_iff hc).mpr fun i hi => ?_) ?_
  · exact div_le_div_of_nonneg_right
      (logb_le_logb_of_le (by norm_num) (hv i hi) (le_occupiedMax v hi)) (Nat.cast_nonneg n)
  obtain ⟨i,hi,he⟩ := occupiedMax_realized hc v
  rw [he]
  exact le_occupiedMax (fun j => logb 2 (v j) / n) hi

/-- Both approximations have the same tolerance, including when the
support consists of a single coordinate. -/
def SparseFormulas (L : ℝ → ℝ) (r : ∀ n k : ℕ, CForm n k → ℝ)
    (n k : ℕ) (c : ℕ → ℂ) (ε : ℝ) : Prop :=
  let a := logb 2 (r n k (T n k (k/2) c)) / n
  |a - occupiedMax (k/2) c (fun i => L ((i:ℝ)/(k/2:ℕ)))| < ε ∧
  |a - logb 2 (occupiedMax (k/2) c (fun i => r n k (F n k i))) / n| < ε

/-- The positive fraction depends on the limiting density and the
tolerance but is chosen before the sequence of sizes. -/
structure SparseLaw (α : ℝ) (L : ℝ → ℝ) (r : ∀ n k : ℕ, CForm n k → ℝ) : Prop where
  continuous : ContinuousOn L (Set.Icc 0 1)
  quantitative : ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧
    ∀ N t : ℕ → ℕ, Sizes α N t → ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      ((coeffSupport (t l/2) c).card : ℝ) ≤ κ * (t l/2:ℕ) →
      SparseFormulas L r (N l) (t l) c ε

variable {α ε s : ℝ} {L : ℝ → ℝ} {r : ∀ n k : ℕ, CForm n k → ℝ}
  {N t J : ℕ → ℕ}

theorem sparse_law_of_approx {A : ℕ → (ℕ → ℂ) → ℝ}
    (h : SparseApprox A L) (hL : ContinuousOn L (Set.Icc 0 1))
    (hp : ∀ n k : ℕ, 3*k ≤ n → ∀ i ≤ k/2, 0 < r n k (F n k i))
    (ha : ∀ N t : ℕ → ℕ, Sizes α N t → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
        |logb 2 (r (N l) (t l) (T (N l) (t l) (t l/2) c)) / N l - A (t l/2) c| < ε) :
    SparseLaw α L r := by
  refine ⟨hL,fun ε hε => ?_⟩
  have he : 0 < ε/4 := by positivity
  obtain ⟨κ,hκ,hA⟩ := h _ he
  refine ⟨κ,hκ,fun N t hn => ?_⟩
  have h1 : ∀ᶠ l in atTop, 1 ≤ κ * ((t l/2:ℕ) : ℝ) := by
    filter_upwards [hn.half_pos, hn.half_large.eventually
      (tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hκ)] with l hD hl
    exact (div_le_iff₀ (by positivity : (0:ℝ) < (t l/2:ℕ))).mp hl.le
  filter_upwards [hn.valid,hn.half_large.eventually hA,ha N t hn _ he,h1]
    with l hv hcost hlog h1' c hc hw
  let n := N l
  let k := t l
  let a := fun b => logb 2 (r n k (T n k (k/2) b)) / n
  let V := fun i : ℕ => L ((i:ℝ)/(k/2:ℕ))
  have hu (b : ℕ → ℂ) (hb : ∃ i ≤ k/2, b i ≠ 0)
      (hw' : ((coeffSupport (k/2) b).card : ℝ) ≤ κ * (k/2:ℕ)) :
      |a b - occupiedMax (k/2) b V| < ε/2 := by
    have h₁ : |a b - A (k/2) b| < ε/4 := hlog b hb
    have h₂ : |A (k/2) b - occupiedMax (k/2) b V| < ε/4 := hcost b hb hw'
    rw [abs_lt] at h₁ h₂ ⊢
    constructor <;> linarith
  let U := fun i => r n k (F n k i)
  have hm : |logb 2 (occupiedMax (k/2) c U) / n - occupiedMax (k/2) c V| < ε/2 := by
    rw [← occupiedMax_log hc U (fun i hi => hp n k hv i (mem_coeffSupport.mp hi).1)]
    refine occupiedMax_error hc fun i hi => ?_
    have hi' : i ≤ k/2 := (mem_coeffSupport.mp hi).1
    have hu' := hu (central i) ⟨i,hi',by simp [central]⟩ (by
      rw [coeffSupport_central hi',Finset.card_singleton,Nat.cast_one]
      exact h1')
    dsimp only [a] at hu'
    rw [central_form n hi',occupiedMax_central hi'] at hu'
    exact hu'
  have hc' := hu c hc hw
  refine ⟨hc'.trans (half_lt_self hε),?_⟩
  change |a c - logb 2 (occupiedMax (k/2) c U) / n| < ε
  rw [abs_lt] at hc' hm ⊢
  constructor <;> linarith

end SpechtRankExponents
