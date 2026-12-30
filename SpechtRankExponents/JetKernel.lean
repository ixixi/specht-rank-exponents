module

public import SpechtRankExponents.Convolution
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Taylor conditions at all projective roots, including infinity. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents
variable {D k i : ℕ} {f g : ℂ[X]} {p : P1}

theorem mem_centers (hg : g ≠ 0) : p ∈ centers k g ↔ 0 < ordAt k g p := by
  cases p with
  | none =>
    by_cases h : g.natDegree < k <;> simp [centers,ordAt,h]
  | some z =>
    simp [centers,ordAt,rootMultiplicity_pos hg,mem_roots hg]
    split <;> simp

theorem pair_jet_finite (z : ℂ) (D i : ℕ) (f : ℂ[X]) :
    pair (jet D (some z) i) f = (taylor z f).coeff i := by
  have h : (pairMap (jet D (some z) i)) = (lcoeff ℂ i).comp (taylor z) := by
    apply LinearMap.ext
    intro q
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
    conv_rhs => rw [q.as_sum_range_C_mul_X_pow]
    rw [map_sum, map_sum]
    apply sum_congr rfl
    intro j _
    rw [← smul_eq_C_mul, map_smul, map_smul, pairMap_apply, pair_X_pow]
    rfl
  exact DFunLike.congr_fun h f

theorem pair_jet_infty (hi : i ≤ D) (f : ℂ[X]) :
    pair (jet D none i) f = f.coeff (D-i) := by
  have h : jet D none i = central (D-i) := by
    ext j
    simp only [jet, central, show i+j=D ↔ j=D-i by omega]
  rw [h,pair_central]

theorem taylor_dvd_iff (z : ℂ) (f : ℂ[X]) (k : ℕ) :
    X ^ k ∣ taylor z f ↔ (X-C z)^k ∣ f := by
  constructor
  · rintro ⟨q,hq⟩
    have h := congrArg (taylor (-z)) hq
    simp only [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_X_pow,
      map_neg,← sub_eq_add_neg] at h
    exact ⟨_,h⟩
  · rintro ⟨q,rfl⟩
    rw [taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right]
    exact dvd_mul_right _ _

theorem jet_vanish_iff (hf : f ≠ 0) (hD : f.natDegree ≤ D) (p : P1) (k : ℕ) :
    (∀ i < k, pair (jet D p i) f = 0) ↔ k ≤ ordAt D f p := by
  cases p with
  | some z =>
    simp_rw [pair_jet_finite]
    rw [← X_pow_dvd_iff,taylor_dvd_iff,ordAt,le_rootMultiplicity_iff hf]
  | none =>
    rw [ordAt]
    constructor
    · intro h
      by_contra! hlt
      have hv := h (D - f.natDegree) hlt
      rw [pair_jet_infty (by omega),Nat.sub_sub_self hD,coeff_natDegree] at hv
      exact leadingCoeff_ne_zero.mpr hf hv
    · intro h i hi
      rw [pair_jet_infty (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- The bound at infinity precisely accounts for the degree of the quotient. -/
theorem formDvd_iff_ordAt (hk : k ≤ D) (hg : g ≠ 0) (hgk : g.natDegree ≤ k)
    (hf : f ≠ 0) (hfD : f.natDegree ≤ D) :
    FormDvd k g D f ↔ ∀ p, ordAt k g p ≤ ordAt D f p := by
  have he : (g ∣ f) ↔ ∀ z : ℂ, g.rootMultiplicity z ≤ f.rootMultiplicity z := by
    rw [IsAlgClosed.dvd_iff_roots_le_roots hg hf,Multiset.le_iff_count]
    simp only [count_roots]
  constructor
  · rintro ⟨_,q,hq,h⟩ p
    cases p with
    | some z => exact he.mp ⟨q,h⟩ z
    | none =>
      have hqn : q ≠ 0 := by rintro rfl; simp [h] at hf
      simp only [ordAt,h,natDegree_mul hg hqn]
      omega
  · intro h
    have h' := h none
    simp only [ordAt] at h'
    obtain ⟨q,hq⟩ := he.mpr (fun z => h (some z))
    have hqn : q ≠ 0 := by rintro rfl; simp [hq] at hf
    have heq : f.natDegree = g.natDegree + q.natDegree := by
      rw [hq,natDegree_mul hg hqn]
    exact ⟨hk,q,by omega,hq⟩

theorem jet_kernel (hk : k ≤ D) (hg : g ≠ 0) (hgk : g.natDegree ≤ k)
    (hfD : f.natDegree ≤ D) :
    (∀ p, ∀ i < ordAt k g p, pair (jet D p i) f = 0) ↔ FormDvd k g D f := by
  by_cases hf : f = 0
  · subst f
    exact iff_of_true (by simp [pair]) ⟨hk,0,by simp,by simp⟩
  simp_rw [jet_vanish_iff hf hfD]
  exact (formDvd_iff_ordAt hk hg hgk hf hfD).symm

end SpechtRankExponents
