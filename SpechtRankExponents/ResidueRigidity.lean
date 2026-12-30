module

public import SpechtRankExponents.ResidueLeading

/-! A minimal annihilator dividing the reduced power lifts to every
precision witnessed by the measurements. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents.Residue

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] [Algebra ℂ K]
variable {d r m D k : ℕ} {f : K[X]} {g : ℂ[X]} {c : ℕ → ℂ}

theorem no_unit (v : Valuation K Γ) (hc : ∀ a : ℂ, v (algebraMap ℂ K a) ≤ 1)
    (hg : MinimalAnnihilator D c k g) (hk : k ≤ m*d)
    (hr : m*d ≤ D) (hD : m*d+d ≤ D+1)
    (hf : f.natDegree ≤ d) (hn : ∀ j, v (f.coeff j) ≤ 1) (hu : ∃ j, v (f.coeff j) = 1)
    (hred : dividesReduction v (m*d) (f^m) k g) (δ : K)
    (hmeas : ∀ j ≤ D-m*d, v (valMeasurement (m*d) (C δ * f^m) c j) < 1)
    (hj : ∀ x ∈ lowJets (m*d) (C δ * f^m) k g, v x ≤ 1) :
    1 ∉ lowJets (m*d) (C δ * f^m) k g := by
  intro hunit
  let B := C δ * f^m
  let T := coeffsOf f ∪ lowJets (m*d) B k g ∪
    (range (D-m*d+1)).image (valMeasurement (m*d) B c)
  have hT (x : K) (hx : x ∈ T) : v x ≤ 1 := by
    rcases mem_union.mp hx with h | h
    · rcases mem_union.mp h with h | h
      · exact coeffsOf_le hn _ h
      · exact hj _ h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (hmeas j (Nat.lt_succ_iff.mp (mem_range.mp hj))).le
  obtain ⟨φ⟩ := exists_specialization v hc T hT
  have hfT (j : ℕ) : f.coeff j ∈ T :=
    mem_union_left _ (mem_union_left _ (coeff_mem _ _))
  have hjetT (p : P1) (i : ℕ) (hi : i < ordAt k g p) : valJet (m*d) B p i ∈ φ.A :=
    φ.mem _ (mem_union_left _ (mem_union_right _ ((mem_lowJets hg.1).mpr ⟨p,i,hi,rfl⟩)))
  have hBd : B.natDegree ≤ m*d :=
    (natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le m hf)
  have hB := project_degree φ.L hBd
  have hu' : (1 : K) ∈ lowJets (m*d) B k g := hunit
  obtain ⟨p,i,hi,hpi⟩ := (mem_lowJets hg.1).mp hu'
  have hu1 : valJet (m*d) (project φ.L B) p i = 1 := by
    rw [project_jet, hpi, φ.one]
  have hne : project φ.L B ≠ 0 := by
    intro he
    simp [he,valJet] at hu1
  have ha : Annihilates D c (m*d) (project φ.L B) := by
    apply project_annihilates φ.L hr hBd
    intro j hj
    apply φ.small _ _ (hmeas j hj)
    exact φ.mem _ (mem_union_right _ (mem_image.mpr
      ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩))
  have hF := φ.project_ne_zero hfT hu
  have hFd := project_degree φ.L hf
  have hdiv := φ.project_power_dvd hf hfT hg.1 hg.2.1.2.1 hk hred
  have horder := (formDvd_iff_ordAt hk hg.1 hg.2.1.2.1 (pow_ne_zero m hF)
    (natDegree_pow_le_of_le m hFd)).mp hdiv
  have hgb : FormDvd k g (m*d) (project φ.L B) := by
    apply minimal_from_orders hg hne ha hF hFd hD
    intro q
    have hq := horder q
    rw [ord_pow hF] at hq
    refine euler_order hF hFd hne hB hq (fun n hn => ?_)
    exact φ.project_euler hf hfT δ q m n (fun j hj => hjetT _ _ (hj.trans_lt hn))
  have hz := (jet_kernel hk hg.1 hg.2.1.2.1 hB).mpr hgb p i hi
  rw [← valJet_complex _ hB, hu1] at hz
  exact one_ne_zero hz

/-- The hypothesis on the reduced power is tested on the coefficients
below the multiplicity at each root. The conclusion holds for *each*
minimal divisor, independent of the size of the finite list. -/
theorem rigidity (v : Valuation K Γ) (hc : ∀ a : ℂ, v (algebraMap ℂ K a) ≤ 1)
    (hg : MinimalAnnihilator D c k g) (hk : k ≤ m*d)
    (hr : m*d ≤ D) (hD : m*d+d ≤ D+1)
    (hf : f.natDegree ≤ d) (hn : ∀ j, v (f.coeff j) ≤ 1) (hu : ∃ j, v (f.coeff j) = 1)
    (hred : dividesReduction v (m*d) (f^m) k g)
    {b : Γ} (hmeas : ∀ j ≤ D-m*d, v (valMeasurement (m*d) (f^m) c j) ≤ b) :
    ∀ p, ∀ i < ordAt k g p, v (valJet (m*d) (f^m) p i) ≤ b := by
  intro p i hi
  by_contra! h
  let S := lowJets (m*d) (f^m) k g
  have hpi : valJet (m*d) (f^m) p i ∈ S := (mem_lowJets hg.1).mpr ⟨p,i,hi,rfl⟩
  obtain ⟨y,hy,hmax⟩ := exists_max_image S v ⟨_,hpi⟩
  have hby := h.trans_le (hmax _ hpi)
  have hy0 : 0 < v y := zero_le.trans_lt hby
  have hy' : y ≠ 0 := v.pos_iff.mp hy0
  refine no_unit v hc hg hk hr hD hf hn hu hred y⁻¹ ?_ ?_ ?_
  · intro j hj
    rw [scalar_measurement, map_mul, map_inv₀, inv_mul_lt_iff₀ hy0, mul_one]
    exact (hmeas j hj).trans_lt hby
  · intro x hx
    obtain ⟨q,a,ha,rfl⟩ := (mem_lowJets hg.1).mp hx
    rw [scalar_jet, map_mul, map_inv₀, inv_mul_le_iff₀ hy0, mul_one]
    exact hmax _ ((mem_lowJets hg.1).mpr ⟨q,a,ha,rfl⟩)
  · obtain ⟨q,a,ha,he⟩ := (mem_lowJets hg.1).mp hy
    refine (mem_lowJets hg.1).mpr ⟨q,a,ha,?_⟩
    rw [scalar_jet, he, inv_mul_cancel₀ hy']

end SpechtRankExponents.Residue
