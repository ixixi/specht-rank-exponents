module

public import SpechtRankExponents.SparseFiniteEuler
public import SpechtRankExponents.ThresholdProduct

/-! A strict finite support bound for arbitrary initial jet spaces. -/
@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace SpechtRankExponents

variable {D k e f : ℕ} {c : ℕ → ℂ} {g : ℂ[X]} {S : Finset P1} {l : P1 → ℕ}

theorem interior_empty_iff :
    (interiorSupport D e f c).card = 0 ↔ ∀ i ∈ coeffSupport D c, i < e ∨ D-i < f := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  constructor
  · intro h i hi
    obtain ⟨hi,hc⟩ := mem_coeffSupport.mp hi
    by_contra! hn
    exact h i (mem_interiorSupport.mpr ⟨hn.1, by omega, hc⟩)
  · intro h i hi
    have := h i (interiorSupport_subset hi)
    obtain ⟨_,_,_⟩ := mem_interiorSupport.mp hi
    omega

/-- The zero chart parameter in risingRoots removes only the origin. -/
theorem nonzero_centers_card (k : ℕ) (hg : g ≠ 0) :
    ((centers k g).filter (fun p => p ≠ some 0 ∧ p ≠ none)).card =
      (risingRoots 0 g).card := by
  have he : (centers k g).filter (fun p => p ≠ some 0 ∧ p ≠ none) =
      (risingRoots 0 g).image some := by
    ext p
    cases p with
    | none => simp
    | some z =>
      simp [mem_centers hg, ordAt, rootMultiplicity_pos hg, mem_risingRoots hg, and_comm]
  rw [he, card_image_of_injective _ (fun _ _ => Option.some.inj)]

/-- The formal degree D+1 is allowed without imposing any windows. -/
theorem sparse_annihilator_bound (hk : k ≤ D+1) (hg : g ≠ 0) (hgk : g.natDegree ≤ k)
    (ha : k ≤ D → Annihilates D c k g) :
    let w := (interiorSupport D (ordAt k g (some 0)) (ordAt k g none) c).card
    w = 0 ∨ D+1-k < ((centers k g).filter (fun p => p ≠ some 0 ∧ p ≠ none)).card * w := by
  dsimp only
  rw [nonzero_centers_card k hg, ← risingRadical_natDegree]
  by_contra! h
  have hroot (z : ℂ) (hz : g.IsRoot z) : z = 0 ∨ (risingRadical 0 g).IsRoot z := by
    by_cases he : z = 0
    · exact Or.inl he
    exact Or.inr (risingRadical_roots.mpr ((mem_risingRoots hg).mpr ⟨he,he,hz⟩))
  have hA : (risingRadical 0 g).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact risingRadical_at_zero _ _
  obtain ⟨w,hw⟩ := Nat.exists_eq_succ_of_ne_zero h.1
  rw [hw] at h
  have hle : (risingRadical 0 g).natDegree * (w+1) ≤ D+1-k := h.2
  exact interior_obstruction hA hg hgk hroot ha hw (by omega)

theorem annihilates_of_endpoints (hk : k ≤ D) (hgk : g.natDegree ≤ k)
    (hc : ∀ i ∈ coeffSupport D c, i < ordAt k g (some 0) ∨ D-i < ordAt k g none) :
    Annihilates D c k g := by
  apply (annihilates_iff hk hgk).mpr
  intro j hj
  apply sum_eq_zero
  intro i _
  by_contra h
  have hm := interior_of_window_term hgk hj hk h
  rw [card_eq_zero.mp (interior_empty_iff.mpr hc)] at hm
  exact notMem_empty _ hm

theorem sparse_annihilates_iff (hk : k ≤ D) (hg : g ≠ 0) (hgk : g.natDegree ≤ k)
    (hr : ((centers k g).filter (fun p => p ≠ some 0 ∧ p ≠ none)).card *
      (coeffSupport D c).card ≤ D+1-k) :
    Annihilates D c k g ↔
      ∀ i ∈ coeffSupport D c, i < ordAt k g (some 0) ∨ D-i < ordAt k g none := by
  refine ⟨fun ha => interior_empty_iff.mp ?_, annihilates_of_endpoints hk hgk⟩
  exact (sparse_annihilator_bound (by omega : k ≤ D+1) hg hgk (fun _ => ha)).resolve_right
    (not_lt.mpr ((Nat.mul_le_mul_left _ (card_le_card interiorSupport_subset)).trans hr))

/-- The roots of the product and the prescribed lengths define exactly the
same jet family, including the case of zero prescribed lengths. -/
theorem centerProduct_jet_range (D : ℕ) (S : Finset P1) (l : P1 → ℕ) :
    let k := ∑ p ∈ S, l p
    let g := centerProduct S l
    Set.range (jets D (centers k g) (ordAt k g)) = Set.range (jets D S l) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨⟨p,hp⟩,i⟩,rfl⟩
    have he := centerProduct_centers_subset _ _ hp
    have hi := i.isLt
    simp only [ordAt_centerProduct,ite_eq_left he] at hi
    exact ⟨⟨⟨p,he⟩,⟨i,hi⟩⟩,rfl⟩
  · rintro _ ⟨⟨⟨p,hp⟩,i⟩,rfl⟩
    have hi : i.val < ordAt (∑ q ∈ S, l q) (centerProduct S l) p := by
      rw [ordAt_centerProduct, ite_eq_left hp]
      exact i.isLt
    have he := (mem_centers (centerProduct_monic S l).ne_zero).mpr
      (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
    exact ⟨⟨⟨p,he⟩,⟨i,hi⟩⟩,rfl⟩

theorem centerProduct_span_iff (hk : (∑ p ∈ S, l p) ≤ D) :
    Annihilates D c (∑ p ∈ S, l p) (centerProduct S l) ↔
      functional D c ∈ Submodule.span ℂ (Set.range (jets D S l)) := by
  rw [annihilates_iff_span hk (centerProduct_monic S l).ne_zero (centerProduct_degree S l),
    centerProduct_jet_range]

theorem nonzero_centerProduct (S : Finset P1) (l : P1 → ℕ) :
    (centers (∑ p ∈ S, l p) (centerProduct S l)).filter (fun p => p ≠ some 0 ∧ p ≠ none) =
      S.filter (fun p => p ≠ some 0 ∧ p ≠ none ∧ 0 < l p) := by
  ext p
  rw [mem_filter, mem_filter, mem_centers (centerProduct_monic S l).ne_zero, ordAt_centerProduct]
  by_cases h : p ∈ S <;> simp [h]
  tauto

/-- The sharp strict inequality, counting only distinct nonzero finite
centres of positive length. There is no restriction on endpoint lengths. -/
theorem sparse_span_bound (hk : (∑ p ∈ S, l p) ≤ D+1)
    (hm : functional D c ∈ Submodule.span ℂ (Set.range (jets D S l))) :
    let w := (interiorSupport D (if some 0 ∈ S then l (some 0) else 0)
      (if none ∈ S then l none else 0) c).card
    w = 0 ∨ D+1-(∑ p ∈ S, l p) <
      (S.filter (fun p => p ≠ some 0 ∧ p ≠ none ∧ 0 < l p)).card * w := by
  have h := sparse_annihilator_bound hk (centerProduct_monic S l).ne_zero
    (centerProduct_degree S l) (fun h => (centerProduct_span_iff h).mpr hm)
  simpa only [ordAt_centerProduct, nonzero_centerProduct] using h

theorem sparse_centerProduct_of_endpoints (hk : (∑ p ∈ S, l p) ≤ D)
    (hc : ∀ i ∈ coeffSupport D c, (i < if some 0 ∈ S then l (some 0) else 0) ∨
      (D-i < if none ∈ S then l none else 0)) :
    Annihilates D c (∑ p ∈ S, l p) (centerProduct S l) := by
  apply annihilates_of_endpoints hk (centerProduct_degree S l)
  simpa only [ordAt_centerProduct]

theorem sparse_span_iff (hk : (∑ p ∈ S, l p) ≤ D+1)
    (hr : (S.filter (fun p => p ≠ some 0 ∧ p ≠ none ∧ 0 < l p)).card *
      (coeffSupport D c).card ≤ D+1-(∑ p ∈ S, l p)) :
    functional D c ∈ Submodule.span ℂ (Set.range (jets D S l)) ↔
      ∀ i ∈ coeffSupport D c, (i < if some 0 ∈ S then l (some 0) else 0) ∨
        (D-i < if none ∈ S then l none else 0) := by
  constructor
  · intro hm
    exact interior_empty_iff.mp ((sparse_span_bound hk hm).resolve_right
      (not_lt.mpr ((Nat.mul_le_mul_left _ (card_le_card interiorSupport_subset)).trans hr)))
  · intro hc
    by_cases h : (∑ p ∈ S, l p) ≤ D
    · exact (centerProduct_span_iff h).mp (sparse_centerProduct_of_endpoints h hc)
    rw [jets_span (Nat.lt_of_not_ge h)]
    exact Submodule.mem_top

/-- An upper bound counting all eligible nonzero finite centres suffices. -/
theorem sparse_centerProduct_iff (hk : (∑ p ∈ S, l p) ≤ D)
    (hs : (S.filter (fun p => p ≠ some 0 ∧ p ≠ none)).card * (coeffSupport D c).card ≤
      D+1 - ∑ p ∈ S, l p) :
    Annihilates D c (∑ p ∈ S, l p) (centerProduct S l) ↔
      ∀ i ∈ coeffSupport D c, (i < if some 0 ∈ S then l (some 0) else 0) ∨
        (D-i < if none ∈ S then l none else 0) := by
  apply (centerProduct_span_iff hk).trans
  apply sparse_span_iff (by omega)
  refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans hs
  intro p hp
  obtain ⟨hp,h₀,hinf,_⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,h₀,hinf⟩

end SpechtRankExponents
