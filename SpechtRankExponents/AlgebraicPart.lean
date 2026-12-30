module

public import SpechtRankExponents.AlgebraicOrbit
public import SpechtRankExponents.MinimalBound
public import SpechtRankExponents.ThresholdTest

/-! Removing transcendental roots from a common annihilator. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents

def conjPoly (σ : AlgAut) (f : ℂ[X]) : ℂ[X] := f.map σ.toRingEquiv.toRingHom

theorem conjPoly_natDegree (σ : AlgAut) (f : ℂ[X]) :
    (conjPoly σ f).natDegree = f.natDegree :=
  natDegree_map_eq_of_injective (RingEquiv.injective σ.toRingEquiv) f

theorem conjPoly_ne_zero (σ : AlgAut) {f : ℂ[X]} (hf : f ≠ 0) : conjPoly σ f ≠ 0 :=
  Polynomial.map_ne_zero hf

theorem ordAt_conjPoly (σ : AlgAut) (k : ℕ) (f : ℂ[X]) (p : P1) :
    ordAt k (conjPoly σ f) (conjPoint σ p) = ordAt k f p := by
  cases p with
  | none => simp [conjPoint,ordAt,conjPoly_natDegree]
  | some z =>
    exact (eq_rootMultiplicity_map (f := σ.toRingEquiv.toRingHom) (p := f)
      σ.injective z).symm

theorem centers_conjPoly (σ : AlgAut) (k : ℕ) {f : ℂ[X]} (hf : f ≠ 0) :
    centers k (conjPoly σ f) = (centers k f).image (conjPoint σ) := by
  ext p
  rw [mem_centers (conjPoly_ne_zero σ hf),mem_image]
  constructor
  · intro hp
    refine ⟨conjPoint σ.symm p, (mem_centers hf).mpr ?_, conjPoint_symm σ.symm p⟩
    rw [← ordAt_conjPoly σ, show conjPoint σ (conjPoint σ.symm p) = p from conjPoint_symm σ.symm p]
    exact hp
  · rintro ⟨q,hq,rfl⟩
    rw [ordAt_conjPoly]
    exact (mem_centers hf).mp hq

variable {D k d : ℕ} {c : ℕ → ℂ} {f : ℂ[X]} {ρ : ℝ}

theorem Annihilates.conjugate (σ : AlgAut) (ha : Annihilates D c k f) :
    Annihilates D (σ ∘ c) k (conjPoly σ f) := by
  rw [annihilates_iff ha.1 (by rw [conjPoly_natDegree]; exact ha.2.1)]
  intro j hj
  have h := congrArg σ ((annihilates_iff ha.1 ha.2.1).mp ha j hj)
  rw [map_sum,map_zero] at h
  simp only [conjPoly,coeff_map, Function.comp_apply, map_mul] at h ⊢
  exact h

theorem conjugate_annihilates (σ : AlgAut) (ha : Annihilates D (σ.symm ∘ c) k f) :
    Annihilates D c k (conjPoly σ f) := by
  simpa only [Function.comp_def, AlgEquiv.apply_symm_apply] using ha.conjugate σ

theorem conjugate_nonzero (σ : AlgAut) (hc : ∃ i ≤ D, c i ≠ 0) :
    ∃ i ≤ D, (σ ∘ c) i ≠ 0 := by
  obtain ⟨i,hi,hn⟩ := hc
  exact ⟨i,hi,fun h => hn (σ.injective (h.trans (map_zero σ).symm))⟩

/-- For all sufficiently large degrees the same threshold works for every
functional and every form with the given degree and support bounds. -/
theorem exists_algebraic_divisor (hρ : 0 < ρ) (d : ℕ) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ (c : ℕ → ℂ) (k : ℕ) (f : ℂ[X]),
      f ≠ 0 → (k:ℝ) ≤ (1-ρ) * D → (centers k f).card ≤ d →
      (∀ σ : AlgAut, Annihilates D (σ ∘ c) k f) →
      ∃ (j : ℕ) (g : ℂ[X]), g.Monic ∧ MinimalAnnihilator D c j g ∧
        FormDvd j g k f ∧ ∀ p ∈ centers j g, IsAlgPoint p := by
  obtain ⟨D₀,hD₀⟩ := minimal_list hρ d
  refine ⟨D₀, ?_⟩
  intro D hD c k f hf hk hd hc
  obtain ⟨s,_,hs,hcover⟩ := hD₀ D hD c k hk
  let T := s.biUnion fun x => centers x.1 x.2
  obtain ⟨σ,hσ⟩ := exists_conjPoint_avoid (centers k f) T
  have hA := conjugate_annihilates σ (hc σ.symm)
  have hn := conjPoly_ne_zero σ hf
  have hcard : (centers k (conjPoly σ f)).card ≤ d := by
    rw [centers_conjPoly σ k hf]
    exact card_image_le.trans hd
  obtain ⟨x,hx,hdvd⟩ := hcover k _ le_rfl hn hA hcard
  obtain ⟨hm,hmin,_,_⟩ := (hs x).mp hx
  have hAlg (p : P1) (hp : p ∈ centers x.1 x.2) : IsAlgPoint p := by
    have hp' := hdvd.centers_subset hmin.2.1.2.1 hn hA.2.1 hp
    rw [centers_conjPoly σ k hf] at hp'
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp'
    rw [conjPoint_isAlg_iff]
    by_contra hq'
    exact hσ q hq hq' (mem_biUnion.mpr ⟨x,hx,hp⟩)
  refine ⟨x.1,x.2,hm,hmin,?_,hAlg⟩
  have hk' : f.natDegree ≤ k := by simpa only [conjPoly_natDegree] using hA.2.1
  apply (formDvd_iff_ordAt hdvd.1 hmin.1 hmin.2.1.2.1 hf hk').mpr
  intro p
  by_cases hp : p ∈ centers x.1 x.2
  · have h := (formDvd_iff_ordAt hdvd.1 hmin.1 hmin.2.1.2.1 hn hA.2.1).mp hdvd p
    have he := ordAt_conjPoly σ k f p
    rw [conjPoint_fixed σ (hAlg _ hp)] at he
    exact h.trans_eq he
  · rw [mem_centers hmin.1] at hp
    omega

theorem algebraic_product_annihilates (hρ : 0 < ρ) (S : Finset P1) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ (c : ℕ → ℂ) (l : P1 → ℕ),
      ↑(∑ p ∈ S, l p) ≤ (1-ρ) * (D : ℝ) →
      (∀ σ : AlgAut, Annihilates D (σ ∘ c) (∑ p ∈ S, l p) (centerProduct S l)) →
      Annihilates D c (∑ p ∈ S.filter IsAlgPoint, l p) (centerProduct (S.filter IsAlgPoint) l) := by
  obtain ⟨D₀,hD₀⟩ := exists_algebraic_divisor hρ S.card
  refine ⟨D₀, ?_⟩
  intro D hD c l hk hc
  have hf := (centerProduct_monic S l).ne_zero
  have he := centerProduct_centers_subset S l
  obtain ⟨j,g,hm,hmin,hdvd,hAlg⟩ := hD₀ D hD c _ _ hf hk (card_le_card he) hc
  have hsub := (hdvd.centers_subset hmin.2.1.2.1 hf (centerProduct_degree S l)).trans he
  refine hmin.2.1.of_dvd (formDvd_centerProduct hm.ne_zero hmin.2.1.2.1
    (fun p hp => mem_filter.mpr ⟨hsub hp,hAlg p hp⟩) ?_) ?_
  · intro p hp
    have h := (formDvd_iff_ordAt hdvd.1 hm.ne_zero hmin.2.1.2.1 hf
      (centerProduct_degree S l)).mp hdvd p
    rwa [ordAt_centerProduct,ite_eq_left (hsub hp)] at h
  · exact (sum_le_sum_of_subset (filter_subset _ _)).trans (hc AlgEquiv.refl).1

end SpechtRankExponents
