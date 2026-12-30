module

public import SpechtRankExponents.ResidueSpecialize

/-! Apply a complex linear functional coefficientwise. Multiplicativity
is used only on the chosen algebra of integral elements. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents.Residue

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] [Algebra ℂ K]
variable {v : Valuation K Γ} {s : Finset K} {d r m D : ℕ} {f : K[X]}

def project (L : K →ₗ[ℂ] ℂ) (f : K[X]) : ℂ[X] :=
  ∑ j ∈ f.support, monomial j (L (f.coeff j))

theorem project_coeff (L : K →ₗ[ℂ] ℂ) (f : K[X]) (j : ℕ) :
    (project L f).coeff j = L (f.coeff j) := by
  rw [project, finsetSum_coeff]
  by_cases h : j ∈ f.support
  · rw [sum_eq_single_of_mem j h]
    · simp
    · intro i _ hi
      simp [coeff_monomial,hi]
  · simp only [mem_support_iff, not_not] at h
    rw [h,map_zero]
    apply sum_eq_zero
    intro i hi
    have hne : i ≠ j := by rintro rfl; exact mem_support_iff.mp hi h
    simp [coeff_monomial,hne]

theorem project_degree (L : K →ₗ[ℂ] ℂ) (hf : f.natDegree ≤ d) :
    (project L f).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [project_coeff, coeff_eq_zero_of_natDegree_lt (hf.trans_lt hj), map_zero]

theorem project_scalar (L : K →ₗ[ℂ] ℂ) (x : K) (a : ℂ) :
    L (x * algebraMap ℂ K a) = L x * a := by
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem project_jet (L : K →ₗ[ℂ] ℂ) (d : ℕ) (f : K[X]) (p : P1) (i : ℕ) :
    valJet d (project L f) p i = L (valJet d f p i) := by
  simp [valJet, project_coeff, map_sum, project_scalar]

theorem project_measurement (L : K →ₗ[ℂ] ℂ) (r : ℕ) (f : K[X]) (c : ℕ → ℂ) (j : ℕ) :
    valMeasurement r (project L f) c j = L (valMeasurement r f c j) := by
  simp [valMeasurement, project_coeff, map_sum, project_scalar]

theorem project_annihilates (L : K →ₗ[ℂ] ℂ) (hr : r ≤ D) (hf : f.natDegree ≤ r)
    {c : ℕ → ℂ} (hpair : ∀ j ≤ D-r, L (valMeasurement r f c j) = 0) :
    Annihilates D c r (project L f) := by
  apply (annihilates_iff hr (project_degree L hf)).mpr
  intro j hj
  have he := (project_measurement L r f c j).trans (hpair j hj)
  simpa [valMeasurement] using he

theorem scalar_jet (a : K) (d : ℕ) (f : K[X]) (p : P1) (i : ℕ) :
    valJet d (C a * f) p i = a * valJet d f p i := by
  simp only [valJet, coeff_C_mul, mul_sum, mul_assoc]

theorem scalar_measurement (a : K) (r : ℕ) (f : K[X]) (c : ℕ → ℂ) (j : ℕ) :
    valMeasurement r (C a * f) c j = a * valMeasurement r f c j := by
  simp only [valMeasurement, coeff_C_mul, mul_sum, mul_assoc]

theorem jet_mem (A : Subalgebra ℂ K) (hf : ∀ j, f.coeff j ∈ A)
    (d : ℕ) (p : P1) (i : ℕ) : valJet d f p i ∈ A :=
  A.sum_mem fun j _ => A.mul_mem (hf j) (A.algebraMap_mem _)

theorem pow_mem (A : Subalgebra ℂ K) (hf : ∀ j, f.coeff j ∈ A) (m j : ℕ) :
    (f^m).coeff j ∈ A := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero, coeff_one]
    split <;> simp
  | succ m ih =>
    rw [pow_succ, coeff_mul]
    exact A.sum_mem fun i _ => A.mul_mem (ih _) (hf _)

theorem Specialization.project_pow (φ : Specialization v s)
    (hf : ∀ j, f.coeff j ∈ φ.A) (m : ℕ) :
    project φ.L (f^m) = (project φ.L f)^m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    ext j
    rw [project_coeff, coeff_one, coeff_one]
    split <;> simp [φ.one]
  | succ m ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext j
    rw [project_coeff, coeff_mul, coeff_mul, map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [project_coeff, project_coeff, φ.mul _ (pow_mem φ.A hf _ _) _ (hf _)]

theorem Specialization.project_ne_zero (φ : Specialization v s)
    (hs : ∀ j, f.coeff j ∈ s) (hu : ∃ j, v (f.coeff j) = 1) :
    project φ.L f ≠ 0 := by
  obtain ⟨j,hj⟩ := hu
  intro hz
  have h := project_coeff φ.L f j
  rw [hz, coeff_zero] at h
  exact φ.unit _ (hs _) hj h.symm

theorem Specialization.coeff_mem (φ : Specialization v s)
    (hs : ∀ j, f.coeff j ∈ s) : ∀ j, f.coeff j ∈ φ.A :=
  fun j => φ.mem _ (hs j)

theorem Specialization.project_power_dvd (φ : Specialization v s) (hf : f.natDegree ≤ d)
    (hs : ∀ j, f.coeff j ∈ s) {k : ℕ} {g : ℂ[X]} (hg : g ≠ 0) (hgk : g.natDegree ≤ k)
    (hk : k ≤ m*d) (hjets : ∀ p, ∀ i < ordAt k g p, v (valJet (m*d) (f^m) p i) < 1) :
    FormDvd k g (m*d) (project φ.L f ^ m) := by
  rw [← φ.project_pow (φ.coeff_mem hs)]
  have hdeg := project_degree φ.L (natDegree_pow_le_of_le m hf)
  apply (jet_kernel hk hg hgk hdeg).mp
  intro p i hi
  rw [← valJet_complex _ hdeg, project_jet]
  exact φ.small _ (jet_mem φ.A (pow_mem φ.A (φ.coeff_mem hs) m) _ _ _) (hjets _ _ hi)

end SpechtRankExponents.Residue
