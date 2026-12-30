module

public import SpechtRankExponents.MinimalGcd

/-! Minimal annihilators up to scale. The nonzero functional condition refers
only to the coefficients in positions 0 through D. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents
variable {D a b k : ℕ} {c : ℕ → ℂ} {f g h : ℂ[X]}

theorem FormDvd.refl (a : ℕ) (f : ℂ[X]) : FormDvd a f a f :=
  ⟨le_rfl, 1, by simp, by simp⟩

theorem FormDvd.trans (hfg : FormDvd a f b g) (hgh : FormDvd b g k h) :
    FormDvd a f k h := by
  obtain ⟨hab, p, hp, rfl⟩ := hfg
  obtain ⟨hbk, q, hq, rfl⟩ := hgh
  exact ⟨hab.trans hbk, p * q, natDegree_mul_le.trans (by omega), mul_assoc _ _ _⟩

theorem FormDvd.ne_zero (hd : FormDvd a f b g) (hg : g ≠ 0) : f ≠ 0 := by
  rintro rfl
  obtain ⟨_, q, _, hq⟩ := hd
  exact hg (hq.trans (zero_mul q))

theorem FormDvd.centers_subset (hd : FormDvd a f b g) (ha : f.natDegree ≤ a)
    (hg : g ≠ 0) (hb : g.natDegree ≤ b) : centers a f ⊆ centers b g := by
  intro p hp
  have hf := hd.ne_zero hg
  exact (mem_centers hg).mpr (((mem_centers hf).mp hp).trans_le
    ((formDvd_iff_ordAt hd.1 hf ha hg hb).mp hd p))

theorem FormDvd.dvd_of_same_degree (hd : FormDvd a f a g) (hg : g ≠ 0) :
    FormDvd a g a f := by
  obtain ⟨_, q, hq, he⟩ := hd
  have hq' := eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)
  rw [hq'] at he
  have hn : q.coeff 0 ≠ 0 := by
    intro h
    simp [h, hg] at he
  refine ⟨le_rfl, C (q.coeff 0)⁻¹, by simp, ?_⟩
  rw [he, mul_assoc, ← C_mul, mul_inv_cancel₀ hn, map_one, mul_one]

theorem FormDvd.eq_of_monic (hd : FormDvd a f a g) (hf : f.Monic) (hg : g.Monic) :
    f = g := by
  obtain ⟨_, q, hq, rfl⟩ := hd
  exact (eq_of_monic_of_dvd_of_natDegree_le hf hg (dvd_mul_right _ _)
    (natDegree_mul_le.trans (by omega))).symm

/-- An annihilator of formal degree zero forces the functional to vanish. -/
theorem Annihilates.coeff_eq_zero (ha : Annihilates D c 0 f) (hf : f ≠ 0)
    {i : ℕ} (hi : i ≤ D) : c i = 0 := by
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ha.2.1)
  have hn : f.coeff 0 ≠ 0 := by
    intro h
    rw [h, map_zero] at he
    exact hf he
  have hp := ha.2.2 (X ^ i) (by simpa)
  rw [he, pair_C_mul, pair_X_pow] at hp
  exact (mul_eq_zero.mp hp).resolve_left hn

theorem Annihilates.pos (ha : Annihilates D c a f) (hf : f ≠ 0)
    (hc : ∃ i ≤ D, c i ≠ 0) : 0 < a := by
  obtain ⟨i, hi, hn⟩ := hc
  by_contra! h
  have : a = 0 := by omega
  subst a
  exact hn (ha.coeff_eq_zero hf hi)

/-- Monic representatives are unique up to the formal degree as well, since
mutual homogeneous divisibility implies equality of the two degree bounds. -/
theorem MinimalAnnihilator.monic_dvd (ha : MinimalAnnihilator D c a f) :
    ∃ g : ℂ[X], g.Monic ∧ MinimalAnnihilator D c a g ∧ FormDvd a g a f := by
  let g := f * C f.leadingCoeff⁻¹
  have hfg : FormDvd a f a g := ⟨le_rfl, C f.leadingCoeff⁻¹, by simp, rfl⟩
  have hm : g.Monic := monic_mul_leadingCoeff_inv ha.1
  have hgf := hfg.dvd_of_same_degree hm.ne_zero
  refine ⟨g, hm, ⟨hm.ne_zero, ha.2.1.of_dvd hfg ha.2.1.1, ?_⟩, hgf⟩
  intro j h hj hh hd
  exact ha.2.2 j h hj hh (hd.trans hgf)

/-- Every nonzero annihilator has a monic minimal annihilating divisor.
This includes all cases with a factor at infinity. -/
theorem Annihilates.exists_minimal_dvd (ha : Annihilates D c a f) (hf : f ≠ 0) :
    ∃ k g, g.Monic ∧ MinimalAnnihilator D c k g ∧ FormDvd k g a f := by
  have ex : ∃ k, ∃ g, Annihilates D c k g ∧ FormDvd k g a f :=
    ⟨a, f, ha, FormDvd.refl _ _⟩
  obtain ⟨g, hg, hd⟩ := Nat.find_spec ex
  have hm : MinimalAnnihilator D c (Nat.find ex) g := by
    refine ⟨hd.ne_zero hf, hg, ?_⟩
    intro j h hj hh hd'
    exact Nat.not_lt_of_le (Nat.find_min' ex ⟨h, hh, hd'.trans hd⟩) hj
  obtain ⟨h, hh, hm', hd'⟩ := hm.monic_dvd
  exact ⟨_, h, hh, hm', hd'.trans hd⟩

theorem Annihilates.exists_minimal_bounded (ha : Annihilates D c a f)
    (hf : f ≠ 0) (hc : ∃ i ≤ D, c i ≠ 0) :
    ∃ k g, g.Monic ∧ MinimalAnnihilator D c k g ∧ FormDvd k g a f ∧
      0 < k ∧ k ≤ a ∧ centers k g ⊆ centers a f := by
  obtain ⟨k, g, hm, hg, hd⟩ := ha.exists_minimal_dvd hf
  exact ⟨k, g, hm, hg, hd, hg.2.1.pos hg.1 hc, hd.1,
    hd.centers_subset hg.2.1.2.1 hf ha.2.1⟩

/-- A minimal annihilator divides any second annihilator whose lcm with
it has degree at most D + 1. -/
theorem MinimalAnnihilator.dvd_of_lcm_le (ha : MinimalAnnihilator D c a f)
    (hb : Annihilates D c b h) (hh : h ≠ 0)
    (hs : a + b ≤ D + 1 + formGcdDegree a f b h) : FormDvd a f b h := by
  have hg := ha.2.1.gcd hb ha.1 hh hs
  have hd := formGcd_dvd_left (b := b) ha.1 hh ha.2.1.2.1
  have he : formGcdDegree a f b h = a :=
    le_antisymm hd.1 (le_of_not_gt (fun hlt => ha.2.2 _ _ hlt hg hd))
  have hd' := formGcd_dvd_right (a := a) ha.1 hh hb.2.1
  rw [he] at hd hd'
  exact (hd.dvd_of_same_degree ha.1).trans hd'

/-- Two distinct monic minimal representatives have homogeneous lcm of
degree at least D + 2. -/
theorem MinimalAnnihilator.eq_of_lcm_le (ha : MinimalAnnihilator D c a f)
    (hb : MinimalAnnihilator D c b h) (hf : f.Monic) (hh : h.Monic)
    (hs : a + b ≤ D + 1 + formGcdDegree a f b h) : a = b ∧ f = h := by
  have hd := ha.dvd_of_lcm_le hb.2.1 hb.1 hs
  have he : a = b := le_antisymm hd.1 (le_of_not_gt (fun hlt => hb.2.2 _ _ hlt ha.2.1 hd))
  subst b
  exact ⟨rfl, hd.eq_of_monic hf hh⟩

/-- The bound of one holds at all finite degrees up to half the ambient
degree plus one half, without any restriction on the number of roots. -/
theorem minimal_card_le_one (s : Finset (ℕ × ℂ[X]))
    (hs : ∀ x ∈ s, x.2.Monic ∧ MinimalAnnihilator D c x.1 x.2 ∧ 2 * x.1 ≤ D + 1) :
    s.card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxm, hxa, hxd⟩ := hs x hx
  obtain ⟨hym, hya, hyd⟩ := hs y hy
  obtain ⟨hk, he⟩ := hxa.eq_of_lcm_le hya hxm hym (by omega)
  exact Prod.ext hk he

end SpechtRankExponents
