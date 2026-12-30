module

public import SpechtRankExponents.ThresholdSlots
public import SpechtRankExponents.SpechtJets

/-! An exact finite threshold test in the coefficient and harmonic models. -/
@[expose] public section
noncomputable section
open Finset Polynomial SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents.JetProfile
variable {b : P1 → ℝ → ℝ} {g y : ℝ} {D N t : ℕ} {c : ℕ → ℂ}

theorem total_length_lt (hb : JetProfile b g) (hy : y < g)
    (hs : (∑ p ∈ hb.eligible hy, jetShare b y p) < 1) (hD : 0 < D) :
    (∑ p ∈ hb.eligible hy, allowedLength b y D p) < D := by
  have := (hb.total_length_le hy D).trans_lt
    (mul_lt_of_lt_one_right (by positivity : (0:ℝ) < D) hs)
  exact_mod_cast this

theorem product_value (hb : JetProfile b g) (hy : y < g) (hD : 0 < D)
    (p : P1) (hp : p ∈ centers (∑ q ∈ hb.eligible hy, allowedLength b y D q)
      (centerProduct (hb.eligible hy) (allowedLength b y D))) :
    b p ((ordAt (∑ q ∈ hb.eligible hy, allowedLength b y D q)
      (centerProduct (hb.eligible hy) (allowedLength b y D)) p : ℝ) / D) ≤ y := by
  have hep := centerProduct_centers_subset _ _ hp
  rw [ordAt_centerProduct,ite_eq_left hep]
  exact (hb.value_grid_iff hy hD (hb.length_lt hy hD hep).le).mpr ⟨hep,le_rfl⟩

/-- A single form tests every nonzero input at the given level and size.
When all allocated lengths vanish, the product is one and the test fails. -/
theorem threshold_iff (hb : JetProfile b g) (hy : y < g)
    (hs : (∑ p ∈ hb.eligible hy, jetShare b y p) < 1) (hD : 0 < D)
    (hc : ∃ i ≤ D, c i ≠ 0) :
    jetCost b D c ≤ y ↔ Annihilates D c (∑ p ∈ hb.eligible hy, allowedLength b y D p)
      (centerProduct (hb.eligible hy) (allowedLength b y D)) := by
  rw [jetCost_le_iff hb hD]
  constructor
  · rintro ⟨k,f,hk,hf,ha,hl⟩
    exact ha.of_dvd (hb.divides_product hy hk hf ha hl) (hb.total_length_lt hy hs hD).le
  intro ha
  have hn := (centerProduct_monic (hb.eligible hy) (allowedLength b y D)).ne_zero
  exact ⟨_,_,ha.pos hn hc,hn,ha,hb.product_value hy hD⟩

theorem threshold_window (hb : JetProfile b g) (hy : y < g)
    (hs : (∑ p ∈ hb.eligible hy, jetShare b y p) < 1) (hD : 0 < D)
    (hc : ∃ i ≤ D, c i ≠ 0) :
    let a := ∑ p ∈ hb.eligible hy, allowedLength b y D p
    let f := centerProduct (hb.eligible hy) (allowedLength b y D)
    jetCost b D c ≤ y ↔ ∀ j ≤ D-a, ∑ i ∈ range (a+1), f.coeff i * c (i+j) = 0 :=
  (hb.threshold_iff hy hs hD hc).trans
    (annihilates_iff (hb.total_length_lt hy hs hD).le (centerProduct_degree _ _))

theorem small_form (hb : JetProfile b g) (hy : y < g)
    (hs : (∑ p ∈ hb.eligible hy, jetShare b y p) < 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ r : ℕ, ∀ D : ℕ, 0 < D → ∃ k : ℕ, ∃ f : ℂ[X],
      f ≠ 0 ∧ k ≤ D ∧ (k:ℝ) ≤ (1-η)*D ∧ (centers k f).card ≤ r ∧
      (∀ p ∈ centers k f, b p ((ordAt k f p:ℝ)/D) ≤ y) ∧
      ∀ c : ℕ → ℂ, (∃ i ≤ D, c i ≠ 0) → (jetCost b D c ≤ y ↔ Annihilates D c k f) := by
  refine ⟨1-∑ p ∈ hb.eligible hy, jetShare b y p,sub_pos.mpr hs,(hb.eligible hy).card,?_⟩
  intro D hD
  refine ⟨_,_,(centerProduct_monic _ _).ne_zero,(hb.total_length_lt hy hs hD).le,?_,
    card_le_card (centerProduct_centers_subset _ _),hb.product_value hy hD,
    fun _ hc => hb.threshold_iff hy hs hD hc⟩
  rw [sub_sub_cancel, mul_comm]
  exact hb.total_length_le hy D

/-- Use the entire fixed set of eligible centres, allowing lengths equal to zero. -/
theorem threshold_span (hb : JetProfile b g) (hy : y < g)
    (hs : (∑ p ∈ hb.eligible hy, jetShare b y p) < 1) (hD : 0 < t/2)
    (hc : ∃ i ≤ t/2, c i ≠ 0) (hN : 3*t ≤ N) (h : jetCost b (t/2) c ≤ y) :
    T N t (t/2) c ∈ Submodule.span ℂ
      (Set.range (spechtJets N t (hb.eligible hy) (allowedLength b y (t/2)))) := by
  have ha := (hb.threshold_iff hy hs hD hc).mp h
  have hm := (annihilates_iff_spechtJets hN ha.1 (centerProduct_monic _ _).ne_zero ha.2.1).mp ha
  apply Submodule.span_mono _ hm
  rintro z ⟨⟨⟨p,hp⟩,i⟩,rfl⟩
  have he := centerProduct_centers_subset _ _ hp
  have hi := i.isLt
  simp only [ordAt_centerProduct,ite_eq_left he] at hi
  exact ⟨⟨⟨p,he⟩,⟨i,hi⟩⟩,rfl⟩

end SpechtRankExponents.JetProfile
