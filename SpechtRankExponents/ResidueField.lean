module

public import SpechtRankExponents.ResidueCover
public import SpechtRankExponents.ValResidue

/-! Identification of the low-jet reduction test with homogeneous
divisibility over the actual residue field. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents.Residue

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] [Algebra ℂ K]
variable {r k : ℕ} {F : K[X]} {g : ℂ[X]}

theorem ext_finite (hF : F ≠ 0) (hr : F.natDegree ≤ r) (z : ℂ) (k : ℕ) :
    (∀ i < k, valJet r F (some z) i = 0) ↔
      k ≤ F.rootMultiplicity (algebraMap ℂ K z) := by
  simp_rw [← valChart_coeff hr, valChart]
  rw [← X_pow_dvd_iff, le_rootMultiplicity_iff hF]
  constructor
  · rintro ⟨q,hq⟩
    have h := congrArg (taylor (-(algebraMap ℂ K z))) hq
    simp only [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_X_pow,
      map_neg,← sub_eq_add_neg] at h
    exact ⟨_,h⟩
  · rintro ⟨q,rfl⟩
    rw [taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right]
    exact dvd_mul_right _ _

theorem ext_infty (hF : F ≠ 0) (hr : F.natDegree ≤ r) (k : ℕ) :
    (∀ i < k, valJet r F none i = 0) ↔ k ≤ r - F.natDegree := by
  simp_rw [← valChart_coeff hr, valChart, coeff_reflect]
  constructor
  · intro h
    by_contra! hlt
    have hv := h (r-F.natDegree) hlt
    rw [revAt_le (by omega),Nat.sub_sub_self hr,coeff_natDegree] at hv
    exact leadingCoeff_ne_zero.mpr hF hv
  · intro h i hi
    rw [revAt_le (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem extended_kernel (hk : k ≤ r) (hg : g ≠ 0) (hgk : g.natDegree ≤ k)
    (hr : F.natDegree ≤ r) :
    (∀ p, ∀ i < ordAt k g p, valJet r F p i = 0) ↔
      ∃ q : K[X], q.natDegree ≤ r-k ∧ F = g.map (algebraMap ℂ K) * q := by
  by_cases hF : F = 0
  · subst F
    exact iff_of_true (by simp [valJet]) ⟨0,by simp,by simp⟩
  have hg' : g.map (algebraMap ℂ K) ≠ 0 := Polynomial.map_ne_zero hg
  constructor
  · intro hj
    have hi := (ext_infty hF hr _).mp (hj none)
    rw [ordAt] at hi
    have hd : g.map (algebraMap ℂ K) ∣ F := by
      apply ((IsAlgClosed.splits g).map _).dvd_of_roots_le_roots hg'
      rw [Multiset.le_iff_count]
      intro z
      rw [count_roots, count_roots]
      by_cases hz : (g.map (algebraMap ℂ K)).IsRoot z
      · obtain ⟨a,rfl⟩ := (IsAlgClosed.splits g).mem_range_of_isRoot hg hz
        rw [← eq_rootMultiplicity_map (algebraMap ℂ K).injective]
        exact (ext_finite hF hr a _).mp (hj (some a))
      · rw [rootMultiplicity_eq_zero hz]
        exact Nat.zero_le _
    obtain ⟨q,hq⟩ := hd
    have hq0 : q ≠ 0 := by rintro rfl; simp [hq] at hF
    have he : F.natDegree = g.natDegree + q.natDegree := by
      rw [hq, natDegree_mul hg' hq0, natDegree_map]
    exact ⟨q,by omega,hq⟩
  · rintro ⟨q,hq,he⟩ p
    have hq0 : q ≠ 0 := by rintro rfl; simp [he] at hF
    cases p with
    | none =>
      rw [ext_infty hF hr, ordAt, he, natDegree_mul hg' hq0, natDegree_map]
      omega
    | some z =>
      rw [ext_finite hF hr, ordAt, he, rootMultiplicity_mul (mul_ne_zero hg' hq0),
        ← eq_rootMultiplicity_map (algebraMap ℂ K).injective]
      exact Nat.le_add_right _ _

variable (v : Valuation K Γ) (hc : ∀ a : ℂ, v (algebraMap ℂ K a) ≤ 1)

def constantToRing : ℂ →+* v.valuationSubring :=
  (algebraMap ℂ K).codRestrict v.valuationSubring fun x =>
    (v.mem_valuationSubring_iff _).mpr (hc x)

def constantToResidue : ℂ →+* IsLocalRing.ResidueField v.valuationSubring :=
  (IsLocalRing.residue _).comp (constantToRing v hc)

theorem reduction_jet (P : Polynomial v.valuationSubring) (r : ℕ) (p : P1) (i : ℕ) :
    letI := (constantToResidue v hc).toAlgebra
    v (valJet r (P.map v.valuationSubring.subtype) p i) < 1 ↔
      valJet r (P.map (IsLocalRing.residue _)) p i = 0 := by
  let _ := (constantToResidue v hc).toAlgebra
  let a : v.valuationSubring :=
    ∑ j ∈ range (r+1), P.coeff j * constantToRing v hc (jet r p i j)
  have he : valJet r (P.map v.valuationSubring.subtype) p i = v.valuationSubring.subtype a := by
    simp only [valJet, a, map_sum, coeff_map, map_mul]
    rfl
  have he' : valJet r (P.map (IsLocalRing.residue _)) p i = IsLocalRing.residue _ a := by
    simp only [valJet, a, map_sum, coeff_map, map_mul]
    rfl
  rw [he,he',IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  rfl

theorem reduction_power_iff (P : Polynomial v.valuationSubring) {d m : ℕ}
    (hd : P.natDegree ≤ d) (hk : k ≤ m*d) (hg : g ≠ 0) (hgk : g.natDegree ≤ k) :
    dividesReduction v (m*d) (P.map v.valuationSubring.subtype ^ m) k g ↔
      ∃ q : Polynomial (IsLocalRing.ResidueField v.valuationSubring),
        q.natDegree ≤ m*d-k ∧
          P.map (IsLocalRing.residue _) ^ m = g.map (constantToResidue v hc) * q := by
  let _ := (constantToResidue v hc).toAlgebra
  have hr := (natDegree_map_le (p := P^m) (f := IsLocalRing.residue v.valuationSubring)).trans
    (natDegree_pow_le_of_le m hd)
  rw [← Polynomial.map_pow, ← Polynomial.map_pow]
  unfold dividesReduction
  refine (forall_congr' fun p => forall_congr' fun i => forall_congr' fun _ =>
    reduction_jet v hc (P^m) _ p i).trans ?_
  exact extended_kernel hk hg hgk hr

/-- Canonical integral lift of a polynomial with bounded coefficients. -/
def integralLift (F : K[X]) (hF : ∀ j, v (F.coeff j) ≤ 1) : Polynomial v.valuationSubring :=
  ∑ j ∈ F.support, monomial j ⟨F.coeff j, (v.mem_valuationSubring_iff _).mpr (hF j)⟩

omit [Algebra ℂ K] in
theorem map_integralLift (F : K[X]) (hF : ∀ j, v (F.coeff j) ≤ 1) :
    (integralLift v F hF).map v.valuationSubring.subtype = F := by
  rw [integralLift, Polynomial.map_sum]
  simp only [Polynomial.map_monomial]
  exact F.as_sum_support.symm

theorem dividesReduction_iff {d m : ℕ} (hd : F.natDegree ≤ d)
    (hF : ∀ j, v (F.coeff j) ≤ 1) (hk : k ≤ m*d) (hg : g ≠ 0) (hgk : g.natDegree ≤ k) :
    dividesReduction v (m*d) (F ^ m) k g ↔
      ∃ q : Polynomial (IsLocalRing.ResidueField v.valuationSubring),
        q.natDegree ≤ m*d-k ∧
          (integralLift v F hF).map (IsLocalRing.residue _) ^ m =
            g.map (constantToResidue v hc) * q := by
  have hi : Function.Injective v.valuationSubring.subtype := Subtype.val_injective
  have hd' : (integralLift v F hF).natDegree ≤ d := by
    rw [← natDegree_map_eq_of_injective hi, map_integralLift]
    exact hd
  simpa only [map_integralLift] using reduction_power_iff v hc _ hd' hk hg hgk

end SpechtRankExponents.Residue
