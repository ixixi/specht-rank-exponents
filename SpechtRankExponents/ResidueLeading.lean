module

public import SpechtRankExponents.ResidueCover
public import SpechtRankExponents.Minimal

/-! A local Euler identity in every chart, including infinity. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents.Residue

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] [Algebra ℂ K]
variable {v : Valuation K Γ} {s : Finset K} {d r m D k : ℕ} {f : K[X]} {g : ℂ[X]}

theorem local_euler (hf : f.natDegree ≤ d) (δ : K) (p : P1) (m n : ℕ) :
    (∑ a ∈ antidiagonal n, valJet d f p a.1 * valJet (m*d) (C δ * f^m) p a.2 *
      algebraMap ℂ K ((a.2 : ℂ) - ↑(m*a.1))) = 0 := by
  have he := Window.euler_sum (valChart d f p) m n
  rw [← mul_zero δ, ← he, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [scalar_jet, valJet_pow hf, valChart_coeff hf, map_sub, map_natCast, map_natCast]
  ac_rfl

theorem Specialization.project_euler (φ : Specialization v s) (hf : f.natDegree ≤ d)
    (hmem : ∀ j, f.coeff j ∈ s) (δ : K) (p : P1) (m n : ℕ)
    (hjet : ∀ j ≤ n, valJet (m*d) (C δ * f^m) p j ∈ φ.A) :
    (∑ a ∈ antidiagonal n, valJet d (project φ.L f) p a.1 *
      valJet (m*d) (project φ.L (C δ * f^m)) p a.2 * ((a.2 : ℂ) - ↑(m*a.1))) = 0 := by
  have he := congrArg φ.L (local_euler hf δ p m n)
  rw [map_zero, map_sum] at he
  rw [← he]
  refine sum_congr rfl fun a ha => ?_
  have hsum : a.1 + a.2 = n := mem_antidiagonal.mp ha
  rw [project_jet, project_jet, project_scalar,
    φ.mul _ (jet_mem φ.A (φ.coeff_mem hmem) _ _ _) _ (hjet _ (by omega))]

variable {F B : ℂ[X]} {p : P1}

theorem jet_zero (hf : F ≠ 0) (hd : F.natDegree ≤ d) {j : ℕ}
    (hj : j < ordAt d F p) : valJet d F p j = 0 := by
  rw [valJet_complex _ hd]
  exact (jet_vanish_iff hf hd p _).mpr le_rfl j hj

theorem jet_first (hf : F ≠ 0) (hd : F.natDegree ≤ d) (p : P1) :
    valJet d F p (ordAt d F p) ≠ 0 := by
  intro h
  have he : ordAt d F p + 1 ≤ ordAt d F p := by
    apply (jet_vanish_iff hf hd p _).mp
    intro j hj
    rw [← valJet_complex _ hd]
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with hje | hjl
    · exact hje.symm ▸ h
    · exact jet_zero hf hd hjl
  omega

theorem ord_pow (hf : F ≠ 0) (p : P1) (m : ℕ) :
    ordAt (m*d) (F^m) p = m * ordAt d F p := by
  cases p with
  | none => rw [ordAt,ordAt,natDegree_pow,Nat.mul_sub]
  | some z =>
    simp only [ordAt]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m hf) hf),
        ih, Nat.succ_mul]

/-- If all the low Euler coefficients vanish, their first possible
nonzero term forces the sum of orders to reach the required multiplicity. -/
theorem euler_order (hf : F ≠ 0) (hd : F.natDegree ≤ d)
    (hb : B ≠ 0) (hr : B.natDegree ≤ r) {l : ℕ}
    (hl : l ≤ m * ordAt d F p)
    (he : ∀ n < l, (∑ a ∈ antidiagonal n, valJet d F p a.1 *
      valJet r B p a.2 * ((a.2 : ℂ) - ↑(m*a.1))) = 0) :
    l ≤ ordAt d F p + ordAt r B p := by
  by_contra! h
  have hu := he _ h
  let e := ordAt d F p
  let j := ordAt r B p
  rw [sum_eq_single_of_mem (e,j) (by simp [e,j])] at hu
  · have hne : (j : ℂ) - ↑(m*e) ≠ 0 := sub_ne_zero.mpr (by
      exact_mod_cast (show j ≠ m*e by unfold e j; omega))
    exact mul_ne_zero (mul_ne_zero (jet_first hf hd p) (jet_first hb hr p)) hne hu
  · rintro ⟨a,b⟩ hab hne
    have hsum : a+b = e+j := mem_antidiagonal.mp hab
    change valJet d F p a * valJet r B p b * _ = 0
    by_cases ha : a < e
    · rw [jet_zero hf hd ha, zero_mul, zero_mul]
    have hbj : b < j := by
      by_contra! h'
      exact hne (Prod.ext (show a=e by omega) (show b=j by omega))
    rw [jet_zero hb hr hbj, mul_zero, zero_mul]

theorem minimal_from_orders {c : ℕ → ℂ}
    (hg : MinimalAnnihilator D c k g)
    (hb : B ≠ 0) (ha : Annihilates D c r B)
    (hf : F ≠ 0) (hd : F.natDegree ≤ d)
    (hs : r+d ≤ D+1)
    (ho : ∀ p, ordAt k g p ≤ ordAt d F p + ordAt r B p) :
    FormDvd k g r B := by
  apply hg.dvd_of_lcm_le ha hb
  have hG : k ≤ d + formGcdDegree k g r B := by
    let T := centers k g
    calc
      k = ∑ p ∈ T, ordAt k g p := (sum_ordAt hg.2.1.2.1).symm
      _ ≤ ∑ p ∈ T, (ordAt d F p + ordAt (formGcdDegree k g r B) (gcd g B) p) := by
        refine sum_le_sum fun p _ => ?_
        rw [ordAt_formGcd hg.1 hb]
        have := ho p
        omega
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact Nat.add_le_add (sum_ordAt_le hf hd T)
          (sum_ordAt_le (gcd_ne_zero_of_left hg.1) (Nat.le_add_right _ _) T)
  omega

end SpechtRankExponents.Residue
