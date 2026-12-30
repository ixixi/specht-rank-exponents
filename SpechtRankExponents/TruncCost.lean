module

public import SpechtRankExponents.Truncated
public import SpechtRankExponents.ThresholdTest

/-! Bounds for a prescribed final index. The coefficients and truncation
index may vary independently at each size. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents
variable {D J k : ℕ} {f : ℂ[X]} {c : ℕ → ℂ}
  {b : P1 → ℝ → ℝ} {g y : ℝ}

theorem risingRoots_card_le_centers (L : ℂ) (k : ℕ) (f : ℂ[X]) :
    (risingRoots L f).card ≤ (centers k f).card := by
  have hs : (risingRoots L f).image some ⊆ centers k f :=
    (image_subset_image ((erase_subset _ _).trans (erase_subset _ _))).trans subset_union_left
  simpa only [card_image_of_injective _ (Option.some_injective _)] using card_le_card hs

/-- The cost at a root of order greater than J dominates the profile
at the next scaled index. -/
theorem JetProfile.next_le_of_order_gt (hb : JetProfile b g) (hD : 0 < D)
    (hf : f ≠ 0) (hk : k ≤ D) (hfk : f.natDegree ≤ k)
    (hp : ∀ p ∈ centers k f, b p ((ordAt k f p : ℝ) / D) ≤ y)
    (ho : J < ordAt k f (some 0)) :
    b (some 0) ((min (J+1) D : ℕ) / (D : ℝ)) ≤ y := by
  have hor := (ordAt_le_degree hf hfk (some 0)).trans hk
  have hc : some (0 : ℂ) ∈ centers k f := (mem_centers hf).mpr (by omega)
  exact (hb.mono _ (nat_div_mem_unit hD (min_le_right _ _)) (nat_div_mem_unit hD hor)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _))).trans (hp _ hc)

/-- A cheap annihilator gives the strict width obstruction at the
last nonzero coordinate. -/
theorem JetProfile.truncated_width (hb : JetProfile b g) (hD : 0 < D) (hj : J ≤ D)
    (h : c J ≠ 0) (ht : ∀ i, J < i → i ≤ D → c i = 0)
    (hf : f ≠ 0) (ha : Annihilates D c k f)
    (hp : ∀ p ∈ centers k f, b p ((ordAt k f p : ℝ) / D) ≤ y)
    (hy : y < b (some 0) ((J : ℝ) / D)) :
    ordAt k f (some 0) ≤ J ∧ D - J < k - ordAt k f (some 0) := by
  have he : ordAt k f (some 0) ≤ J := by
    by_contra! ho
    have hor := (ordAt_le_degree hf ha.2.1 (some 0)).trans ha.1
    have hv := hb.next_le_of_order_gt hD hf ha.1 ha.2.1 hp ho
    exact hy.not_ge ((hb.mono _ (nat_div_mem_unit hD hj)
      (nat_div_mem_unit hD (min_le_right _ _))
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _))).trans hv)
  exact ⟨he, ha.last_width hf hj h ht he⟩

/-- The elementary upper bound is valid without a nonvanishing
assumption, also when J equals the ambient degree. -/
theorem JetProfile.tail_cost_le (hb : JetProfile b g) (hD : 0 < D)
    (hj : J ≤ D) (ht : ∀ i, J < i → i ≤ D → c i = 0) :
    jetCost b D c ≤ b (some 0) ((min (J+1) D : ℕ) / (D : ℝ)) := by
  rcases lt_or_eq_of_le hj with hj | rfl
  · rw [min_eq_left hj]
    let f := lineAt (some 0) ^ (J+1)
    have hf : f ≠ 0 := (lineAt_pow_monic _ _).ne_zero
    have hd : f.natDegree ≤ J+1 := lineAt_pow_degree _ _
    have ho : ordAt (J+1) f (some 0) = J+1 := ordAt_lineAt_pow_self _ _
    apply (jetCost_le_iff hb hD).mpr
    refine ⟨J + 1, f, by omega, hf, annihilates_of_tail hf hj hd ht (by omega), ?_⟩
    intro p hp
    have he : p = some 0 := by
      by_contra hn
      have hle := sum_ordAt_le hf hd {p, some 0}
      rw [sum_pair hn, ho] at hle
      have := (mem_centers hf).mp hp
      omega
    rw [he, ho]
  · rw [min_eq_right (Nat.le_succ _), div_self (by positivity), hb.top]
    exact jetCost_le_top hb hD c

/-- The degree and support bounds are uniform over all forms below
one fixed sublevel. -/
theorem JetProfile.sublevel_size (hb : JetProfile b g) (hy : y < g)
    (hk : 0 < k) (hf : f ≠ 0) (ha : Annihilates D c k f)
    (hp : ∀ p ∈ centers k f, b p ((ordAt k f p : ℝ) / D) ≤ y) :
    (k : ℝ) ≤ D * (∑ p ∈ hb.eligible hy, jetShare b y p) ∧
      (centers k f).card ≤ (hb.eligible hy).card := by
  refine ⟨(Nat.cast_le.mpr (hb.divides_product hy hk hf ha hp).1).trans
    (hb.total_length_le hy D), card_le_card ?_⟩
  intro p h
  exact ((hb.value_grid_iff hy (hk.trans_le ha.1)
    ((ordAt_le_degree hf ha.2.1 p).trans ha.1)).mp (hp p h)).1

/-- Below a fixed level, an optimal annihilator of an admissible
truncation has order strictly above J once D is sufficiently large. -/
theorem JetProfile.rising_cost_lower (hb : JetProfile b g) (hy : y < g)
    (hs : (∑ p ∈ hb.eligible hy, jetShare b y p) < 1) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ J ≤ D, ∀ L u v : ℂ,
      L * rising u (J+1) * rising v J * rising (v-u) J ≠ 0 →
      jetCost b D (risingSeq L u v J) ≤ y →
      b (some 0) ((min (J+1) D : ℕ) / (D : ℝ)) ≤ jetCost b D (risingSeq L u v J) := by
  let t := ∑ p ∈ hb.eligible hy, jetShare b y p
  let r := (hb.eligible hy).card
  obtain ⟨M, hM⟩ := exists_nat_gt (((2 * r + 1 : ℕ) : ℝ) / (1 - t))
  refine ⟨M + 1, ?_⟩
  intro D hD J _ L u v hadm hcost
  have hd : 0 < D := by omega
  obtain ⟨k, f, hk, hf, ha, hp⟩ := (jetCost_le_iff hb hd).mp
    (le_refl (jetCost b D (risingSeq L u v J)))
  obtain ⟨hdeg, hcard⟩ := hb.sublevel_size hy hk hf ha (fun p h => (hp p h).trans hcost)
  have hgap : 2 * r + 1 + k ≤ D := by
    have hlow := (div_lt_iff₀ (show 0 < 1 - t from sub_pos.mpr hs)).mp
      (hM.trans_le (Nat.cast_le.mpr (show M ≤ D by omega)))
    change (k : ℝ) ≤ D * t at hdeg
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_add]
    linarith
  have hroots : (risingRoots L f).card ≤ r := (risingRoots_card_le_centers L k f).trans hcard
  exact hb.next_le_of_order_gt hd hf ha.1 ha.2.1 hp
    (rising_annihilator_order hadm hf ha (by omega))

/-- If every individual coordinate meets a fixed cost threshold, the
common test polynomial has no coefficient up to and including J. -/
theorem JetProfile.prefix_lower (hb : JetProfile b g)
    (hshares : ∀ z, ∀ hz : z < g, (∑ p ∈ hb.eligible hz, jetShare b z p) < 1)
    (hD : 0 < D) (hj : J ≤ D) (hc : ∀ i ≤ J, jetCost b D (central i) ≤ y) :
    b (some 0) ((min (J+1) D : ℕ) / (D : ℝ)) ≤ y := by
  rcases lt_or_ge y g with hy | hy
  · obtain ⟨_, _, _, h⟩ := hb.small_form hy (hshares _ hy)
    obtain ⟨k, f, hf, hk, _, _, hp, hall⟩ := h D hD
    have ha (i : ℕ) (hi : i ≤ J) : Annihilates D (central i) k f :=
      (hall _ ⟨i, hi.trans hj, by simp [central]⟩).mp (hc i hi)
    have ho : J < ordAt k f (some 0) := by
      change J + 1 ≤ f.rootMultiplicity 0
      rw [le_rootMultiplicity_iff hf, map_zero, sub_zero, X_pow_dvd_iff]
      intro i hi
      have he := (ha i (by omega)).2.2 1 (by simp)
      rwa [mul_one, pair_central] at he
    exact hb.next_le_of_order_gt hD hf hk (ha 0 (Nat.zero_le _)).2.1 hp ho
  · have h := nat_div_mem_unit hD (min_le_right (J+1) D)
    exact (hb.mono _ h ⟨zero_le_one, le_rfl⟩ h.2).trans ((hb.top _).le.trans hy)

/-- Exact finite evaluation of the variational maximum of a coordinate
prefix. No statement about the exact tensor rank is made here. -/
theorem JetProfile.prefix_exact (hb : JetProfile b g)
    (hshares : ∀ z, ∀ hz : z < g, (∑ p ∈ hb.eligible hz, jetShare b z p) < 1)
    (hD : 0 < D) (hj : J ≤ D) :
    (range (J+1)).sup' (nonempty_range_iff.mpr (by omega))
      (fun i => jetCost b D (central i)) =
    b (some 0) ((min (J+1) D : ℕ) / (D : ℝ)) := by
  apply le_antisymm
  · apply sup'_le
    intro i hi
    apply hb.tail_cost_le hD hj
    intro l hl _
    have := mem_range.mp hi
    simp [central, show l ≠ i by omega]
  · apply hb.prefix_lower hshares hD hj
    intro i hi
    exact le_sup' (fun j => jetCost b D (central j)) (mem_range.mpr (by omega))

end SpechtRankExponents
