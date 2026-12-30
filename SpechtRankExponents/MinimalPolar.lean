module

public import SpechtRankExponents.Minimal
public import SpechtRankExponents.JetSpan

/-! Polarization and annihilators with a single projective root. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents
variable {D k i : ℕ} {c : ℕ → ℂ} {g : ℂ[X]}

/-- The polynomial with value at z given by pairing against (X + z)^D. -/
def polar (D : ℕ) (c : ℕ → ℂ) : ℂ[X] :=
  ∑ i ∈ range (D+1), C (↑(D.choose i) * c (D-i)) * X^i

theorem polar_degree (D : ℕ) (c : ℕ → ℂ) : (polar D c).natDegree ≤ D := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans (by simpa using hi)

theorem polar_coeff (c : ℕ → ℂ) (hi : i ≤ D) :
    (polar D c).coeff i = ↑(D.choose i) * c (D-i) := by
  simp only [polar, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range,
    Nat.lt_succ_iff, hi, ↓reduceIte]

theorem polar_ne_zero (hc : ∃ i ≤ D, c i ≠ 0) : polar D c ≠ 0 := by
  obtain ⟨i, hi, hn⟩ := hc
  intro h
  have he := polar_coeff c (Nat.sub_le D i)
  rw [h, coeff_zero, Nat.sub_sub_self hi] at he
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le D i)).ne') hn he.symm

private theorem pair_binomial (c : ℕ → ℂ) (D : ℕ) (g : ℂ[X]) (z : ℂ) :
    pair c ((C z + g)^D) =
      ∑ i ∈ range (D+1), ↑(D.choose i) * pair c (g^(D-i)) * z^i := by
  rw [add_pow, pair_sum]
  apply sum_congr rfl
  intro i _
  rw [← map_pow, ← map_natCast C, mul_comm _ (C _), pair_C_mul, pair_C_mul]
  ring

theorem polar_eval (c : ℕ → ℂ) (D : ℕ) (z : ℂ) :
    (polar D c).eval z = pair c ((X + C z)^D) := by
  rw [add_comm, pair_binomial, polar, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X, pair_X_pow]

theorem polar_taylor_coeff (c : ℕ → ℂ) (hi : i ≤ D) (z : ℂ) :
    (taylor z (polar D c)).coeff i = ↑(D.choose i) * pair c ((X + C z)^(D-i)) := by
  have he : taylor z (polar D c) = ∑ j ∈ range (D+1),
      C (↑(D.choose j) * pair c ((X + C z)^(D-j))) * X^j := by
    apply Polynomial.funext
    intro x
    rw [taylor_eval, polar_eval, map_add, add_left_comm X, pair_binomial, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [he]
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range,
    Nat.lt_succ_iff, hi, ↓reduceIte]

/-- The inverse of polarization on the finite coefficient range. -/
def polarInverse (D : ℕ) (g : ℂ[X]) (j : ℕ) : ℂ := g.coeff (D-j) / D.choose (D-j)

theorem polar_inverse (h : g.natDegree ≤ D) : polar D (polarInverse D g) = g := by
  ext i
  by_cases hi : i ≤ D
  · rw [polar_coeff _ hi, polarInverse, Nat.sub_sub_self hi]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hi).ne')
  · rw [coeff_eq_zero_of_natDegree_lt ((polar_degree D _).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (h.trans_lt (by omega))]

/-- The chart of the degree-one form vanishing at the specified point. -/
def lineAt : P1 → ℂ[X]
  | some z => X - C z
  | none => 1

/-- In the dual chart, [1:z] corresponds to a zero at -z. -/
def polarPoint : P1 → P1 := Option.map Neg.neg

theorem polarPoint_injective : Function.Injective polarPoint := by
  intro p q
  cases p <;> cases q <;> simp [polarPoint]

theorem lineAt_pow_monic (p : P1) (k : ℕ) : (lineAt p ^ k).Monic := by
  cases p with
  | some z => exact (monic_X_sub_C z).pow k
  | none => simp [lineAt]

theorem lineAt_pow_degree (p : P1) (k : ℕ) : (lineAt p ^ k).natDegree ≤ k := by
  cases p <;> simp [lineAt, natDegree_pow]

theorem lineAt_pow_centers (p : P1) (hk : 0 < k) :
    centers k (lineAt p ^ k) = {p} := by
  ext x
  cases x <;> cases p <;> simp [lineAt, centers, natDegree_pow, hk, hk.ne']

theorem ordAt_lineAt_pow_self (p : P1) (k : ℕ) : ordAt k (lineAt p ^ k) p = k := by
  by_cases hk : 0 < k
  · simpa [lineAt_pow_centers p hk] using sum_ordAt (lineAt_pow_degree p k)
  have : k = 0 := by omega
  subst k
  cases p <;> simp [ordAt]

private theorem shifted_annihilates_iff (z : ℂ) (hk : k ≤ D) :
    Annihilates D c k ((X - C z)^k) ↔
      ∀ i ≤ D-k, pair c ((X - C z)^(D-i)) = 0 := by
  constructor
  · intro h i hi
    rw [show D-i = k + (D-i-k) by omega, pow_add]
    exact h.2.2 _ (by simp [natDegree_pow]; omega)
  · intro h
    refine ⟨hk, by simp [natDegree_pow], ?_⟩
    intro Q hQ
    have he : Q = ∑ j ∈ range (D-k+1),
        C ((taylor z Q).coeff j) * (X - C z)^j := by
      have h' := congrArg (taylor (-z)) ((taylor z Q).as_sum_range_C_mul_X_pow'
        (n := D-k+1) (by rw [natDegree_taylor]; omega))
      simpa only [taylor_taylor, neg_add_cancel, taylor_zero, map_sum, taylor_mul, taylor_C,
        taylor_X_pow, map_neg, ← sub_eq_add_neg] using h'
    rw [he, Finset.mul_sum, pair_sum]
    apply sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    have h' := h (D-(k+j)) (by omega)
    rw [Nat.sub_sub_self (by omega)] at h'
    rw [mul_left_comm, pair_C_mul, ← pow_add, h', mul_zero]

/-- A pure power annihilates precisely when the polar has the complementary
order of vanishing at the dual point. This includes the point at infinity. -/
theorem annihilates_lineAt_pow_iff (hc : ∃ j ≤ D, c j ≠ 0) (hk : k ≤ D) (p : P1) :
    Annihilates D c k (lineAt p ^ k) ↔ D-k+1 ≤ ordAt D (polar D c) (polarPoint p) := by
  rw [← jet_vanish_iff (polar_ne_zero hc) (polar_degree D _)]
  cases p with
  | some z =>
    rw [lineAt, shifted_annihilates_iff z hk]
    apply forall_congr'
    intro i
    rw [Nat.lt_succ_iff]
    apply forall_congr'
    intro hi
    have hiD : i ≤ D := by omega
    change _ ↔ pair (jet D (some (-z)) i) _ = 0
    rw [pair_jet_finite, polar_taylor_coeff _ hiD, map_neg, ← sub_eq_add_neg,
      mul_eq_zero, or_iff_right (Nat.cast_ne_zero.mpr (Nat.choose_pos hiD).ne')]
  | none =>
    rw [annihilates_iff hk (lineAt_pow_degree none k)]
    simp only [lineAt, one_pow, coeff_one, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_range, Nat.zero_lt_succ, ↓reduceIte, zero_add]
    apply forall_congr'
    intro i
    rw [Nat.lt_succ_iff]
    apply forall_congr'
    intro hi
    have hiD : i ≤ D := by omega
    change _ ↔ pair (jet D none i) _ = 0
    rw [pair_jet_infty hiD, polar_coeff _ (Nat.sub_le D i), Nat.sub_sub_self hiD,
      mul_eq_zero, or_iff_right (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le D i)).ne')]

/-- A form supported at one projective point is a power of its line, up to scale. -/
theorem lineAt_pow_dvd_of_centers_subset (hg : g ≠ 0) (hkg : g.natDegree ≤ k)
    {p : P1} (hs : centers k g ⊆ {p}) : FormDvd k (lineAt p ^ k) k g := by
  have he : ordAt k g p = k := by
    have h : ∑ q ∈ centers k g, ordAt k g q = ∑ q ∈ ({p} : Finset P1), ordAt k g q := by
      apply sum_subset hs
      intro q _ hq
      exact Nat.eq_zero_of_not_pos (mt (mem_centers hg).mpr hq)
    rw [sum_ordAt hkg, sum_singleton] at h
    exact h.symm
  apply (formDvd_iff_ordAt le_rfl (lineAt_pow_monic p k).ne_zero
    (lineAt_pow_degree p k) hg hkg).mpr
  intro q
  by_cases hq : q = p
  · rw [hq, he, ordAt_lineAt_pow_self]
  by_cases hk : 0 < k
  · have hn : q ∉ centers k (lineAt p ^ k) := by simpa [lineAt_pow_centers p hk]
    exact Nat.le_of_not_gt (fun h => hn ((mem_centers (lineAt_pow_monic p k).ne_zero).mpr
      (lt_of_le_of_lt (Nat.zero_le _) h)))
  have hl := sum_ordAt_le (lineAt_pow_monic p k).ne_zero (lineAt_pow_degree p k) {q}
  rw [sum_singleton] at hl
  omega

theorem minimal_lineAt_pow_iff (hc : ∃ j ≤ D, c j ≠ 0)
    (hk : k ≤ D) (hp : 0 < k) (p : P1) :
    MinimalAnnihilator D c k (lineAt p ^ k) ↔
      ordAt D (polar D c) (polarPoint p) = D-k+1 := by
  have hn := (lineAt_pow_monic p k).ne_zero
  constructor
  · intro h
    have hl := (annihilates_lineAt_pow_iff hc hk p).mp h.2.1
    refine le_antisymm (le_of_not_gt ?_) hl
    intro hgt
    have ha := (annihilates_lineAt_pow_iff hc (show k-1 ≤ D by omega) p).mpr (by omega)
    apply h.2.2 _ _ (by omega) ha
    refine ⟨by omega, lineAt p ^ (k-(k-1)), lineAt_pow_degree _ _, ?_⟩
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  · intro he
    refine ⟨hn, (annihilates_lineAt_pow_iff hc hk p).mpr he.ge, ?_⟩
    intro j f hj ha hd
    have hs := hd.centers_subset ha.2.1 hn (lineAt_pow_degree p k)
    rw [lineAt_pow_centers p hp] at hs
    have hf := hd.ne_zero hn
    have hd' := (lineAt_pow_dvd_of_centers_subset hf ha.2.1 hs).dvd_of_same_degree hf
    have hl := (annihilates_lineAt_pow_iff hc ha.1 p).mp (ha.of_dvd hd' ha.1)
    omega

/-- Every nonzero one-root annihilator determines a root of the polar whose
multiplicity is at least D - k + 1. -/
theorem Annihilates.polar_order (ha : Annihilates D c k g) (hg : g ≠ 0)
    (hc : ∃ j ≤ D, c j ≠ 0) {p : P1} (hs : centers k g ⊆ {p}) :
    D-k+1 ≤ ordAt D (polar D c) (polarPoint p) := by
  have hd := (lineAt_pow_dvd_of_centers_subset hg ha.2.1 hs).dvd_of_same_degree hg
  exact (annihilates_lineAt_pow_iff hc ha.1 p).mp (ha.of_dvd hd ha.1)

theorem MinimalAnnihilator.pure (ha : MinimalAnnihilator D c k g) (hm : g.Monic)
    (hc : ∃ j ≤ D, c j ≠ 0) (hs : (centers k g).card ≤ 1) :
    ∃ p : P1, g = lineAt p ^ k ∧ ordAt D (polar D c) (polarPoint p) = D-k+1 := by
  have hk := ha.2.1.pos ha.1 hc
  have hne : (centers k g).Nonempty := by
    by_contra h
    have he := sum_ordAt ha.2.1.2.1
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at he
    omega
  obtain ⟨p, hp⟩ := hne
  have hd := lineAt_pow_dvd_of_centers_subset ha.1 ha.2.1.2.1
    (p := p) (fun x hx => mem_singleton.mpr (card_le_one.mp hs x hx p hp))
  have he := (hd.eq_of_monic (lineAt_pow_monic p k) hm).symm
  refine ⟨p, he, (minimal_lineAt_pow_iff hc ha.2.1.1 hk p).mp ?_⟩
  rwa [← he]

end SpechtRankExponents
