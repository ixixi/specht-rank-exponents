module

public import SpechtRankExponents.SparseFiniteSupport
public import SpechtRankExponents.RisingSupport

/-! A shifted Euler operator deletes one interior index while charging
only the degree of a polynomial covering the nonzero finite roots. -/
@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace SpechtRankExponents

variable {D k i j : ℕ} {c : ℕ → ℂ} {g A : ℂ[X]}

theorem euler_degree_le (F : ℂ[X]) : (X * derivative F).natDegree ≤ F.natDegree := by
  by_cases hd : derivative F = 0
  · simp [hd]
  rw [natDegree_X_mul hd, natDegree_derivative]
  have := derivative_ne_zero.mp hd
  omega

theorem pair_shifted_euler (a : ℕ) (c : ℕ → ℂ) (F : ℂ[X]) :
    pair (fun i => (i - (a:ℂ)) * c i) F =
      pair c (X * derivative F) - a * pair c F := by
  rw [pair_range _ (le_refl F.natDegree), pair_range _ (euler_degree_le F),
    pair_range _ (le_refl F.natDegree), Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [euler_coeff]
  ring

theorem Annihilates.shifted_euler (h : Annihilates D c k g) (hg : g ≠ 0)
    (hA : A ≠ 0) (hroot : ∀ z, g.IsRoot z → z = 0 ∨ A.IsRoot z)
    (hk : k + A.natDegree ≤ D) (a : ℕ) :
    Annihilates D (fun i => (i - (a:ℂ)) * c i) (k + A.natDegree) (g * A) := by
  obtain ⟨H,hH,he⟩ := euler_multiple hg hA hroot
  refine ⟨hk, natDegree_mul_le.trans (Nat.add_le_add_right h.2.1 _), ?_⟩
  intro Q hQ
  have hAQ : (A * Q).natDegree ≤ D-k := natDegree_mul_le.trans (by omega)
  have hdeg : (H * Q + X * derivative (A * Q)).natDegree ≤ D-k :=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega))
      ((euler_degree_le _).trans hAQ))
  have hid : X * derivative (g * (A * Q)) =
      g * (H * Q + X * derivative (A * Q)) := by
    rw [derivative_mul]
    calc
      _ = A * (X * derivative g) * Q + g * (X * derivative (A * Q)) := by ring
      _ = _ := by rw [he]; ring
  rw [mul_assoc, pair_shifted_euler, hid, h.2.2 _ hdeg, h.2.2 _ hAQ, mul_zero, sub_zero]

/-- Only interior indices can contribute to any window. -/
theorem interior_of_window_term (hgk : g.natDegree ≤ k) (hj : j ≤ D-k) (hk : k ≤ D)
    (h : g.coeff i * c (i+j) ≠ 0) :
    i+j ∈ interiorSupport D (ordAt k g (some 0)) (ordAt k g none) c := by
  have hi := left_ne_zero_of_mul h
  have ht : g.natTrailingDegree ≤ i :=
    le_of_not_gt fun hl => hi (coeff_eq_zero_of_lt_natTrailingDegree hl)
  have hd : i ≤ g.natDegree :=
    le_of_not_gt fun hl => hi (coeff_eq_zero_of_natDegree_lt hl)
  rw [mem_interiorSupport, ordAt, ordAt]
  have he : g.rootMultiplicity 0 = g.natTrailingDegree := by
    simp [rootMultiplicity_eq_natTrailingDegree]
  exact ⟨by omega, by omega, right_ne_zero_of_mul h⟩

/-- If just one interior index remains, its windows cut out a gap in g. -/
theorem interior_singleton_gap (hgk : g.natDegree ≤ k)
    (ha : k ≤ D → Annihilates D c k g)
    (hi : interiorSupport D (ordAt k g (some 0)) (ordAt k g none) c = {i})
    (hj : j ≤ i) (hw : i < j + (D+1-k)) : g.coeff j = 0 := by
  have hk : k ≤ D := by omega
  have hc := (mem_interiorSupport.mp (hi.symm ▸ mem_singleton_self i :
    i ∈ interiorSupport D (ordAt k g (some 0)) (ordAt k g none) c)).2.2
  by_cases hjk : j ≤ k
  · have h := (annihilates_iff hk hgk).mp (ha hk) (i-j) (by omega)
    rw [sum_eq_single_of_mem j (mem_range.mpr (by omega)), Nat.add_sub_of_le hj] at h
    · exact (mul_eq_zero.mp h).resolve_right hc
    · intro t _ hne
      by_contra hn
      have ht := interior_of_window_term hgk (show i-j ≤ D-k by omega) hk hn
      rw [hi, mem_singleton] at ht
      omega
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- No nonempty interior support can fit this budget. The conditional
annihilation test includes the vacuous top degree k = D+1. -/
theorem interior_obstruction (hA : A.coeff 0 ≠ 0) (hg : g ≠ 0) (hgk : g.natDegree ≤ k)
    (hroot : ∀ z, g.IsRoot z → z = 0 ∨ A.IsRoot z)
    (ha : k ≤ D → Annihilates D c k g) {w : ℕ}
    (hw : (interiorSupport D (ordAt k g (some 0)) (ordAt k g none) c).card = w+1)
    (hb : k + A.natDegree * (w+1) ≤ D+1) : False := by
  induction w generalizing k g c with
  | zero =>
    obtain ⟨i,hi⟩ := card_eq_one.mp hw
    have hm : i ∈ interiorSupport D (ordAt k g (some 0)) (ordAt k g none) c := by
      rw [hi]; exact mem_singleton_self _
    obtain ⟨ht,hd,_⟩ := mem_interiorSupport.mp hm
    rw [ordAt] at hd
    have ht' : g.natTrailingDegree ≤ i := by
      simpa [ordAt, rootMultiplicity_eq_natTrailingDegree] using ht
    simp only [zero_add, mul_one] at hb
    have hgap := gap_ends_support hg hA hroot ht' (show A.natDegree ≤ D+1-k by omega)
      (fun _ => interior_singleton_gap hgk ha hi)
    omega
  | succ w ih =>
    let S := interiorSupport D (ordAt k g (some 0)) (ordAt k g none) c
    obtain ⟨a,haS⟩ := card_pos.mp (show 0 < S.card from hw.symm ▸ Nat.succ_pos _)
    have hA' : A ≠ 0 := by rintro rfl; simp at hA
    have hn := mul_ne_zero hg hA'
    have hzero : ¬ A.IsRoot 0 := by rwa [coeff_zero_eq_eval_zero] at hA
    have he : ordAt (k + A.natDegree) (g*A) (some 0) = ordAt k g (some 0) := by
      rw [ordAt, ordAt, rootMultiplicity_mul hn, rootMultiplicity_eq_zero hzero, add_zero]
    have hf : ordAt (k + A.natDegree) (g*A) none = ordAt k g none := by
      rw [ordAt, ordAt, natDegree_mul hg hA']; omega
    have hr : ∀ z, (g*A).IsRoot z → z = 0 ∨ A.IsRoot z := by
      intro z hz
      rw [IsRoot.def, eval_mul, mul_eq_zero, ← IsRoot.def, ← IsRoot.def] at hz
      exact hz.elim (hroot z) Or.inr
    let d : ℕ → ℂ := fun i => (i - (a:ℂ)) * c i
    have hs : interiorSupport D (ordAt k g (some 0)) (ordAt k g none) d = S.erase a := by
      ext i
      simp only [S, mem_erase, mem_interiorSupport, d, ne_eq, mul_eq_zero,
        sub_eq_zero, Nat.cast_inj]
      tauto
    apply ih hn (natDegree_mul_le.trans (Nat.add_le_add_right hgk _)) hr
      (c := d) (fun h => (ha (by omega)).shifted_euler hg hA' hroot h a)
    · rw [he, hf, hs, card_erase_of_mem haS]
      change S.card = w+1+1 at hw
      omega
    · rw [Nat.mul_succ] at hb
      omega

end SpechtRankExponents
