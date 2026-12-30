module

public import SpechtRankExponents.ResidueProject
public import SpechtRankExponents.JetSpan

/-! Descent of a finite cover by homogeneous divisibility conditions. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents.Residue

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] [Algebra ℂ K]
variable {v : Valuation K Γ} {d r m D k : ℕ} {f : K[X]} {g : ℂ[X]} {c : ℕ → ℂ}

def coeffsOf (f : K[X]) : Finset K := insert 0 (f.support.image f.coeff)

omit [Algebra ℂ K] in
theorem coeff_mem (f : K[X]) (j : ℕ) : f.coeff j ∈ coeffsOf f := by
  by_cases h : f.coeff j = 0
  · simp [coeffsOf,h]
  · exact mem_insert_of_mem (mem_image.mpr ⟨j,mem_support_iff.mpr h,rfl⟩)

omit [Algebra ℂ K] in
theorem coeffsOf_le (hf : ∀ j, v (f.coeff j) ≤ 1) (x : K) (hx : x ∈ coeffsOf f) :
    v x ≤ 1 := by
  rcases mem_insert.mp hx with rfl | h
  · simp
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact hf j

def lowJets (r : ℕ) (f : K[X]) (k : ℕ) (g : ℂ[X]) : Finset K :=
  (centers k g).biUnion (fun p => (range (ordAt k g p)).image (valJet r f p))

theorem mem_lowJets (hg : g ≠ 0) {x : K} :
    x ∈ lowJets r f k g ↔ ∃ p, ∃ i < ordAt k g p, valJet r f p i = x := by
  constructor
  · intro h
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp h
    obtain ⟨i,hi,he⟩ := mem_image.mp hp
    exact ⟨p,i,mem_range.mp hi,he⟩
  · rintro ⟨p,i,hi,rfl⟩
    exact mem_biUnion.mpr ⟨p,(mem_centers hg).mpr (by omega),
      mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩⟩

omit [Algebra ℂ K] in
theorem pow_bound (hf : ∀ j, v (f.coeff j) ≤ 1) (m j : ℕ) :
    v ((f^m).coeff j) ≤ 1 := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero, coeff_one]
    split <;> simp
  | succ m ih =>
    rw [pow_succ, coeff_mul]
    apply v.map_sum_le
    intro a _
    rw [map_mul]
    exact (mul_le_mul_of_nonneg (ih _) (hf _) zero_le zero_le).trans_eq (one_mul _)

theorem centers_pow_le {F : ℂ[X]} (hF : F ≠ 0) (hd : F.natDegree ≤ d) (m : ℕ) :
    (centers (m*d) (F^m)).card ≤ d := by
  have hsub : centers (m*d) (F^m) ⊆ centers d F := by
    intro p hp
    cases p with
    | none =>
      rw [mem_centers (pow_ne_zero m hF),ordAt,natDegree_pow] at hp
      rw [mem_centers hF,ordAt]
      by_contra! h
      have := Nat.mul_le_mul_left m (show d ≤ F.natDegree by omega)
      omega
    | some z =>
      rw [mem_centers (pow_ne_zero m hF),ordAt,rootMultiplicity_pos (pow_ne_zero m hF),
        IsRoot.def, eval_pow] at hp
      rw [mem_centers hF,ordAt,rootMultiplicity_pos hF,IsRoot.def]
      exact by_contra fun h => pow_ne_zero m h hp
  refine (card_le_card hsub).trans ?_
  calc
    _ = ∑ _p ∈ centers d F, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ centers d F, ordAt d F p := sum_le_sum fun _ hp => (mem_centers hF).mp hp
    _ = d := sum_ordAt hd

/-- Vanishing after reduction can be tested by strict inequalities on the
low jets, including the chart at infinity. -/
def dividesReduction (v : Valuation K Γ) (r : ℕ) (F : K[X]) (k : ℕ) (g : ℂ[X]) : Prop :=
  ∀ p, ∀ i < ordAt k g p, v (valJet r F p i) < 1

theorem cover (v : Valuation K Γ) (hc : ∀ a : ℂ, v (algebraMap ℂ K a) ≤ 1)
    (s : Finset (ℕ × ℂ[X]))
    (hs : ∀ x ∈ s, x.2 ≠ 0 ∧ x.2.natDegree ≤ x.1 ∧ x.1 ≤ m*d)
    (hcover : ∀ F : ℂ[X], F ≠ 0 → Annihilates D c (m*d) F →
      (centers (m*d) F).card ≤ d → ∃ x ∈ s, FormDvd x.1 x.2 (m*d) F)
    (hr : m*d ≤ D) (hf : f.natDegree ≤ d)
    (hn : ∀ j, v (f.coeff j) ≤ 1) (hu : ∃ j, v (f.coeff j) = 1)
    (hmeas : ∀ j ≤ D-m*d, v (valMeasurement (m*d) (f^m) c j) < 1) :
    ∃ x ∈ s, dividesReduction v (m*d) (f^m) x.1 x.2 := by
  let T := coeffsOf f ∪ s.biUnion (fun x => lowJets (m*d) (f^m) x.1 x.2)
  have hT (y : K) (hy : y ∈ T) : v y ≤ 1 := by
    rcases mem_union.mp hy with h | h
    · exact coeffsOf_le hn y h
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp h
    obtain ⟨p,i,_,rfl⟩ := (mem_lowJets (hs x hx).1).mp hy
    exact valJet_nonneg v hc (pow_bound hn m) _ _ _
  obtain ⟨φ⟩ := exists_specialization v hc T hT
  have hmem (j : ℕ) : f.coeff j ∈ T := mem_union_left _ (coeff_mem f j)
  have hf' := φ.coeff_mem hmem
  have hF := φ.project_ne_zero hmem hu
  have hFd := project_degree φ.L hf
  have ha : Annihilates D c (m*d) (project φ.L f ^ m) := by
    rw [← φ.project_pow hf']
    apply project_annihilates φ.L hr (natDegree_pow_le_of_le m hf)
    intro j hj
    apply φ.small _ _ (hmeas j hj)
    exact φ.A.sum_mem fun i _ => φ.A.mul_mem (pow_mem φ.A hf' _ _) (φ.A.algebraMap_mem _)
  obtain ⟨x,hx,hdiv⟩ := hcover _ (pow_ne_zero m hF) ha (centers_pow_le hF hFd m)
  obtain ⟨hg,hgd,hgr⟩ := hs x hx
  rw [← φ.project_pow hf'] at hdiv
  have hdeg := project_degree φ.L (natDegree_pow_le_of_le m hf)
  refine ⟨x,hx,fun p i hi => ?_⟩
  have hey := (jet_kernel hgr hg hgd hdeg).mpr hdiv p i hi
  rw [← valJet_complex _ hdeg, project_jet] at hey
  have hy : valJet (m*d) (f^m) p i ∈ T := mem_union_right _
    (mem_biUnion.mpr ⟨x,hx,(mem_lowJets hg).mpr ⟨p,i,hi,rfl⟩⟩)
  exact lt_of_le_of_ne (hT _ hy) fun he => φ.unit _ hy he hey

end SpechtRankExponents.Residue
