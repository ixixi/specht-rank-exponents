module

public import SpechtRankExponents.SparseLimitLaw

/-! Uniform noncancellation, the support needed for a fixed loss, and
the exponent of each single basis element, including both endpoints. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Filter Topology Real
namespace SpechtRankExponents.SparseLaw
open Block

variable {α ε s : ℝ} {L : ℝ → ℝ} {r : ∀ n k : ℕ, CForm n k → ℝ}
  {N t J : ℕ → ℕ}

/-- A single density neighborhood and cutoff suffice, even for a small
positive fraction of all coordinates. -/
theorem near (h : SparseLaw α L r) (ha : 0 < α) (ha' : α ≤ 1/3) (he : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ n k : ℕ, m ≤ n → 3*k ≤ n → |(k:ℝ)/n - α| < δ →
      ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) → ((coeffSupport (k/2) c).card : ℝ) ≤ κ * (k/2:ℕ) →
      SparseFormulas L r n k c ε := by
  obtain ⟨κ,hκ,hu⟩ := h.quantitative ε he
  exact ⟨κ,hκ,(Net.eventually_sizes_iff ha ha' _).mp hu⟩

/-- An exponent drop of at least ε requires strictly more than κD terms. -/
theorem drop (h : SparseLaw α L r) (he : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ N t : ℕ → ℕ, Sizes α N t → ∀ᶠ l in atTop, ∀ c : ℕ → ℂ,
      (∃ i ≤ t l/2, c i ≠ 0) →
      ε ≤ logb 2 (occupiedMax (t l/2) c (fun i => r (N l) (t l) (F (N l) (t l) i))) / N l -
        logb 2 (r (N l) (t l) (T (N l) (t l) (t l/2) c)) / N l →
      κ * (t l/2:ℕ) < ((coeffSupport (t l/2) c).card : ℝ) := by
  obtain ⟨κ,hκ,hu⟩ := h.quantitative ε he
  refine ⟨κ,hκ,fun N t hn => ?_⟩
  filter_upwards [hu N t hn] with l hl c hc hdrop
  by_contra! hw
  have hb := (hl c hc hw).2
  rw [abs_sub_comm] at hb
  exact (not_lt.mpr hdrop) ((le_abs_self _).trans_lt hb)

/-- Any sublinear upper bound on the support may vary with the sizes. -/
theorem uniform (h : SparseLaw α L r) (hn : Sizes α N t)
    {w : ℕ → ℕ} (hw : Tendsto (fun l => (w l:ℝ)/(t l/2:ℕ)) atTop (𝓝 0))
    (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      (coeffSupport (t l/2) c).card ≤ w l → SparseFormulas L r (N l) (t l) c ε := by
  obtain ⟨κ,hκ,hu⟩ := h.quantitative ε he
  filter_upwards [hu N t hn,hn.half_pos,hw.eventually_lt_const hκ] with l hl hD hw' c hc hcard
  exact hl c hc ((Nat.cast_le.mpr hcard).trans
    ((div_le_iff₀ (by positivity : (0:ℝ) < (t l/2:ℕ))).mp hw'.le))

theorem uniform_by_degree (h : SparseLaw α L r) (hn : Sizes α N t)
    {w : ℕ → ℕ} (hw : Tendsto (fun D => (w D:ℝ)/D) atTop (𝓝 0)) (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      (coeffSupport (t l/2) c).card ≤ w (t l/2) → SparseFormulas L r (N l) (t l) c ε :=
  h.uniform hn (w := fun l => w (t l/2)) (hw.comp hn.half_large) he

theorem coordinate (h : SparseLaw α L r) (hn : Sizes α N t) (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ i ≤ t l/2,
      |logb 2 (r (N l) (t l) (F (N l) (t l) i)) / N l - L ((i:ℝ)/(t l/2:ℕ))| < ε := by
  have hu := h.uniform_by_degree hn (w := fun _ => 1)
    (by simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))) he
  filter_upwards [hu] with l hl i hi
  have hh := (hl (central i) ⟨i,hi,by simp [central]⟩
    (by rw [coeffSupport_central hi,Finset.card_singleton])).1
  rw [central_form _ hi,occupiedMax_central hi] at hh
  exact hh

theorem individual (h : SparseLaw α L r) (hn : Cut α s N t J) :
    Tendsto (fun l => logb 2 (r (N l) (t l) (F (N l) (t l) (J l))) / N l)
      atTop (𝓝 (L s)) := by
  have hm : ∀ᶠ l in atTop, frac t J l ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [hn.toSizes.half_pos,hn.index] with l hd hi using nat_div_mem_unit hd hi
  have ht : Tendsto (fun l => L (frac t J l)) atTop (𝓝 (L s)) :=
    (h.continuous s hn.range).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hn.order,hm⟩)
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [h.coordinate hn.toSizes (half_pos hδ),hn.index,
    Metric.tendsto_nhds.mp ht _ (half_pos hδ)] with l hl hi h'
  have hu := hl _ hi
  rw [Real.dist_eq,abs_lt] at h' ⊢
  unfold frac at h'
  rw [abs_lt] at hu
  constructor <;> linarith

end SpechtRankExponents.SparseLaw
