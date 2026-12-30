module

public import SpechtRankExponents.AlgebraicPart

/-! The restricted cost uses the endpoint if no algebraically supported form exists. -/
@[expose] public section
noncomputable section
open Polynomial Finset SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents

/-- Maxima attained on the support of annihilators with algebraic roots. -/
def jetAlgCosts (b : P1 → ℝ → ℝ) (D : ℕ) (c : ℕ → ℂ) : Set ℝ :=
  {v | ∃ (k : ℕ) (f : ℂ[X]), 0 < k ∧ f ≠ 0 ∧ Annihilates D c k f ∧
    (∀ p ∈ centers k f, IsAlgPoint p) ∧
    ∃ p ∈ centers k f, v = b p ((ordAt k f p : ℝ) / D) ∧
      ∀ q ∈ centers k f, b q ((ordAt k f q : ℝ) / D) ≤ v}

/-- Insert the endpoint so the infimum has the correct empty-set value. -/
def jetAlgCost (b : P1 → ℝ → ℝ) (g : ℝ) (D : ℕ) (c : ℕ → ℂ) : ℝ :=
  sInf (insert g (jetAlgCosts b D c))

variable {b b' : P1 → ℝ → ℝ} {g g' y ε : ℝ} {D N t k : ℕ} {c : ℕ → ℂ} {f : ℂ[X]}

theorem jetAlgCost_empty (h : jetAlgCosts b D c = ∅) (g : ℝ) : jetAlgCost b g D c = g := by
  simp [jetAlgCost,h]

theorem jetAlgCosts_subset : jetAlgCosts b D c ⊆ jetCosts b D c := by
  rintro v ⟨k,f,hk,hf,ha,_,h⟩
  exact ⟨k,f,hk,hf,ha,h⟩

theorem jetAlgCost_nonempty (hb : JetProfile b g) (h : (jetAlgCosts b D c).Nonempty) :
    jetAlgCost b g D c = sInf (jetAlgCosts b D c) := by
  obtain ⟨v,hv⟩ := h
  have hD : 0 < D := by
    obtain ⟨k,_,hk,_,ha,_⟩ := hv
    exact hk.trans_le ha.1
  have hbd := (hb.cost_attained hD c).bddBelow.mono jetAlgCosts_subset
  rw [jetAlgCost,csInf_insert hbd ⟨v,hv⟩]
  exact min_eq_right ((csInf_le hbd hv).trans (hb.cost_le_top (jetAlgCosts_subset hv)))

theorem jetCost_lower_bound_alg (hb : JetProfile b g) (hD : 0 < D) (c : ℕ → ℂ) :
    jetCost b D c ∈ lowerBounds (insert g (jetAlgCosts b D c)) := by
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl|h
  · exact jetCost_le_top hb hD c
  · exact (hb.cost_attained hD c).2 (jetAlgCosts_subset h)

theorem jetCost_le_jetAlgCost (hb : JetProfile b g) (hD : 0 < D) (c : ℕ → ℂ) :
    jetCost b D c ≤ jetAlgCost b g D c :=
  le_csInf (Set.insert_nonempty _ _) (fun _ hv => jetCost_lower_bound_alg hb hD c hv)

theorem jetAlgCost_le_top (hb : JetProfile b g) (hD : 0 < D) (c : ℕ → ℂ) :
    jetAlgCost b g D c ≤ g :=
  csInf_le ⟨_,jetCost_lower_bound_alg hb hD c⟩ (Set.mem_insert g _)

theorem jetAlgCost_le (hb : JetProfile b g) (hk : 0 < k) (hf : f ≠ 0)
    (ha : Annihilates D c k f) (halg : ∀ p ∈ centers k f, IsAlgPoint p)
    (he : ∀ p ∈ centers k f, b p ((ordAt k f p : ℝ) / D) ≤ y) :
    jetAlgCost b g D c ≤ y := by
  obtain ⟨p,hp,hmax⟩ := exists_mem_eq_sup' (centers_nonempty_of_positive hk ha.2.1)
    (fun p => b p ((ordAt k f p : ℝ) / D))
  have hm : b p ((ordAt k f p : ℝ) / D) ∈ jetAlgCosts b D c :=
    ⟨k,f,hk,hf,ha,halg,p,hp,rfl,fun q hq => (le_sup' _ hq).trans_eq hmax⟩
  exact (csInf_le ⟨_,jetCost_lower_bound_alg hb (hk.trans_le ha.1) c⟩
    (Set.mem_insert_of_mem _ hm)).trans (he p hp)

/-- A one-sided bound on profiles passes through the restricted infima. -/
theorem jetAlgCost_le_add (hb : JetProfile b g) (hb' : JetProfile b' g')
    (h : ∀ p, ∀ s ∈ Set.Icc (0:ℝ) 1, b p s ≤ b' p s + ε) (hD : 0 < D) (c : ℕ → ℂ) :
    jetAlgCost b g D c ≤ jetAlgCost b' g' D c + ε := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (Set.insert_nonempty _ _)
  intro v hv
  rw [sub_le_iff_le_add]
  rcases Set.mem_insert_iff.mp hv with htop|hv
  · have hg := h none 1 ⟨zero_le_one,le_rfl⟩
    rw [hb.top, hb'.top, ← htop] at hg
    exact (jetAlgCost_le_top hb hD c).trans hg
  obtain ⟨k,f,hk,hf,ha,halg,_,_,_,hmax⟩ := hv
  apply jetAlgCost_le hb hk hf ha halg
  intro p hp
  exact (h p _ (nat_div_mem_unit hD ((ordAt_le_degree hf ha.2.1 p).trans ha.1))).trans
    (add_le_add_left (hmax p hp) ε)

namespace JetProfile

/-- One cutoff for all coefficient vectors at a fixed threshold. -/
theorem algebraic_test (hb : JetProfile b g) (hy : y < g)
    (hs : (∑ p ∈ hb.eligible hy, jetShare b y p) < 1) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, 0 < D → ∀ c : ℕ → ℂ, (∃ i ≤ D, c i ≠ 0) →
      (∀ σ : AlgAut, jetCost b D (σ ∘ c) ≤ y) →
      let S := (hb.eligible hy).filter IsAlgPoint
      let l := allowedLength b y D
      Annihilates D c (∑ p ∈ S, l p) (centerProduct S l) := by
  obtain ⟨D₀,hD₀⟩ := algebraic_product_annihilates (sub_pos.mpr hs) (hb.eligible hy)
  refine ⟨D₀, ?_⟩
  intro D hD hd c hc he
  apply hD₀ D hD c
  · rw [sub_sub_cancel, mul_comm]
    exact hb.total_length_le hy D
  · intro σ
    exact (hb.threshold_iff hy hs hd (conjugate_nonzero σ hc)).mp (he σ)

theorem algebraic_cost_test (hb : JetProfile b g) (hy : y < g)
    (hs : (∑ p ∈ hb.eligible hy, jetShare b y p) < 1) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, 0 < D → ∀ c : ℕ → ℂ, (∃ i ≤ D, c i ≠ 0) →
      (∀ σ : AlgAut, jetCost b D (σ ∘ c) ≤ y) → jetAlgCost b g D c ≤ y := by
  obtain ⟨D₀,hD₀⟩ := hb.algebraic_test hy hs
  refine ⟨D₀, ?_⟩
  intro D hD hd c hc he
  have ha := hD₀ D hD hd c hc he
  let S := (hb.eligible hy).filter IsAlgPoint
  let l := allowedLength b y D
  have hn := (centerProduct_monic S l).ne_zero
  refine jetAlgCost_le hb (ha.pos hn hc) hn ha ?_ ?_
  · exact fun p hp => (mem_filter.mp (centerProduct_centers_subset S l hp)).2
  intro p hp
  have hp' := centerProduct_centers_subset S l hp
  have hep := (mem_filter.mp hp').1
  rw [ordAt_centerProduct,ite_eq_left hp']
  exact (hb.value_grid_iff hy hd (hb.length_lt hy hd hep).le).mpr ⟨hep,le_rfl⟩

theorem algebraic_span_test (hb : JetProfile b g) (hy : y < g)
    (hs : (∑ p ∈ hb.eligible hy, jetShare b y p) < 1) :
    ∃ D₀ : ℕ, ∀ t : ℕ, D₀ ≤ t/2 → 0 < t/2 → ∀ c : ℕ → ℂ, (∃ i ≤ t/2, c i ≠ 0) →
      (∀ σ : AlgAut, jetCost b (t/2) (σ ∘ c) ≤ y) → ∀ N : ℕ, 3*t ≤ N →
      T N t (t/2) c ∈ Submodule.span ℂ (Set.range (spechtJets N t
        ((hb.eligible hy).filter IsAlgPoint) (allowedLength b y (t/2)))) := by
  obtain ⟨D₀,hD₀⟩ := hb.algebraic_test hy hs
  refine ⟨D₀, ?_⟩
  intro t hD hd c hc he N hN
  have ha := hD₀ (t/2) hD hd c hc he
  have hm := (annihilates_iff_spechtJets hN ha.1 (centerProduct_monic _ _).ne_zero ha.2.1).mp ha
  apply Submodule.span_mono _ hm
  rintro z ⟨⟨⟨p,hp⟩,i⟩,rfl⟩
  have he := centerProduct_centers_subset _ _ hp
  have hi := i.isLt
  simp only [ordAt_centerProduct,ite_eq_left he] at hi
  exact ⟨⟨⟨p,he⟩,⟨i,hi⟩⟩,rfl⟩

end JetProfile
end SpechtRankExponents
