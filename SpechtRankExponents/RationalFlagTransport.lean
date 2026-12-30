module

public import SpechtRankExponents.RationalFlagPoint
public import SpechtRankExponents.AlgebraicRank
public import SpechtRankExponents.FixedPrice
public import SpechtRankExponents.LimitEnvelope

/-! Transport both the spectral point and the coefficient vector. Here the
automorphism is allowed to move algebraic numbers as well as transcendental ones. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Finset Polynomial Module
open scoped Classical

namespace SpechtRankExponents.Net
open Block Binary

theorem price_conjugate_le (σ : ℂ ≃+* ℂ) (φ : Point) (N t j : ℕ) (c : ℕ → ℂ) :
    (conjugatePoint σ φ).price N t (T N t j (σ ∘ c)) ≤ φ.price N t (T N t j c) := by
  let B := finBasis ℂ (Harmonic N t)
  change φ.val (fun x y z => σ.symm (T N t j (σ ∘ c) (B x) (B y) (B z))) ≤ _
  simp only [T_conjugate,RingEquiv.symm_apply_apply]
  exact φ.price_upper (conjHarmonic σ.symm ∘ B) (conjHarmonic σ.symm ∘ B)
    (conjHarmonic σ.symm ∘ B)

theorem price_conjugate (σ : ℂ ≃+* ℂ) (φ : Point) (N t j : ℕ) (c : ℕ → ℂ) :
    (conjugatePoint σ φ).price N t (T N t j (σ ∘ c)) = φ.price N t (T N t j c) := by
  refine le_antisymm (price_conjugate_le σ φ N t j c) ?_
  simpa only [conjugatePoint_inverse,Function.comp_def,RingEquiv.symm_apply_apply] using
    price_conjugate_le σ.symm (conjugatePoint σ φ) N t j (σ ∘ c)

theorem jet_conjugate (σ : ℂ ≃+* ℂ) (D : ℕ) (p : P1) (i : ℕ) :
    jet D (p.map σ) i = σ ∘ jet D p i := by
  funext j
  cases p with
  | some z => simp [jet_finite_eq]
  | none => simp [jet,apply_ite σ]

theorem envelope_conjugate (σ : ℂ ≃+* ℂ) (φ : Point) (α : ℝ) (p : P1) (s : ℝ) :
    envelope (conjugatePoint σ φ) α (p.map σ) s = envelope φ α p s := by
  simp only [envelope,scores,jetLog,harmonicJet,jet_conjugate,price_conjugate]

theorem ordAt_map_equiv (σ : ℂ ≃+* ℂ) (k : ℕ) (f : ℂ[X]) (p : P1) :
    ordAt k (f.map σ.toRingHom) (p.map σ) = ordAt k f p := by
  cases p with
  | none => simp [ordAt]
  | some z =>
    exact (eq_rootMultiplicity_map (f := σ.toRingHom) (p := f) σ.injective z).symm

theorem centers_map_equiv (σ : ℂ ≃+* ℂ) (k : ℕ) {f : ℂ[X]} (hf : f ≠ 0) :
    centers k (f.map σ.toRingHom) = (centers k f).image (Option.map σ) := by
  ext p
  rw [mem_centers (Polynomial.map_ne_zero hf),mem_image]
  constructor
  · intro hp
    have he : (p.map σ.symm).map σ = p := by cases p <;> simp
    refine ⟨p.map σ.symm,(mem_centers hf).mpr ?_,he⟩
    rwa [← ordAt_map_equiv σ k f (p.map σ.symm),he]
  · rintro ⟨q,hq,rfl⟩
    rw [ordAt_map_equiv]
    exact (mem_centers hf).mp hq

theorem annihilates_map_iff (σ : ℂ ≃+* ℂ) (D k : ℕ) (c : ℕ → ℂ) (f : ℂ[X]) :
    Annihilates D (σ ∘ c) k (f.map σ.toRingHom) ↔ Annihilates D c k f := by
  have he : (f.map σ.toRingHom).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective σ.injective f
  by_cases h : k ≤ D ∧ f.natDegree ≤ k
  · rw [annihilates_iff h.1 (he.le.trans h.2),annihilates_iff h.1 h.2]
    refine forall_congr' fun j => forall_congr' fun _ => ?_
    rw [← σ.injective.eq_iff (a := ∑ i ∈ range (k+1), f.coeff i * c (i+j)) (b := 0)]
    simp only [coeff_map,Function.comp_apply,map_sum,map_zero,map_mul]
    rfl
  exact ⟨fun ha => (h ⟨ha.1,he.ge.trans ha.2.1⟩).elim,fun ha => (h ⟨ha.1,ha.2.1⟩).elim⟩

theorem jetCosts_subset_conjugate (σ : ℂ ≃+* ℂ) (φ : Point) (α : ℝ) (D : ℕ) (c : ℕ → ℂ) :
    jetCosts (envelope φ α) D c ⊆ jetCosts (envelope (conjugatePoint σ φ) α) D (σ ∘ c) := by
  rintro v ⟨k,f,hk,hf,hA,p,hp,hv,h⟩
  refine ⟨k,_,hk,Polynomial.map_ne_zero hf,(annihilates_map_iff σ D k c f).mpr hA,
    p.map σ,?_,?_,?_⟩
  · rw [centers_map_equiv σ k hf]
    exact mem_image_of_mem _ hp
  · rwa [ordAt_map_equiv,envelope_conjugate]
  · intro q hq
    rw [centers_map_equiv σ k hf] at hq
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
    rw [ordAt_map_equiv,envelope_conjugate]
    exact h r hr

theorem jetCost_conjugate (σ : ℂ ≃+* ℂ) (φ : Point) (α : ℝ) (D : ℕ) (c : ℕ → ℂ) :
    jetCost (envelope (conjugatePoint σ φ) α) D (σ ∘ c) = jetCost (envelope φ α) D c := by
  refine congrArg sInf (Set.Subset.antisymm ?_ (jetCosts_subset_conjugate σ φ α D c))
  simpa only [conjugatePoint_inverse,Function.comp_def,RingEquiv.symm_apply_apply] using
    jetCosts_subset_conjugate σ.symm (conjugatePoint σ φ) α D (σ ∘ c)

end SpechtRankExponents.Net
