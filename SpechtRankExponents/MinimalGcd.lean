module

public import SpechtRankExponents.JetKernel

/-! The homogeneous gcd and the sum of the two spaces of multiples. -/
@[expose] public section
noncomputable section
open Polynomial
open scoped Classical

namespace SpechtRankExponents

section Field
variable {K : Type*} [Field K] {a b D : ℕ} {f h : K[X]}

/-- The affine gcd has to be supplied with the common multiplicity at infinity. -/
def formGcdDegree (a : ℕ) (f : K[X]) (b : ℕ) (h : K[X]) : ℕ :=
  (gcd f h).natDegree + min (a - f.natDegree) (b - h.natDegree)

theorem formGcdDegree_comm (a : ℕ) (f : K[X]) (b : ℕ) (h : K[X]) :
    formGcdDegree a f b h = formGcdDegree b h a f := by
  simp only [formGcdDegree, gcd_comm f h, min_comm (a - f.natDegree)]

theorem formGcdDegree_le_left (hf : f ≠ 0) (ha : f.natDegree ≤ a) :
    formGcdDegree a f b h ≤ a := by
  have := natDegree_le_of_dvd (gcd_dvd_left f h) hf
  unfold formGcdDegree
  omega

theorem formGcdDegree_le_right (hh : h ≠ 0) (hb : h.natDegree ≤ b) :
    formGcdDegree a f b h ≤ b := by
  rw [formGcdDegree_comm]
  exact formGcdDegree_le_left hh hb

/-- Reduce the first Bézout coefficient modulo the second cofactor. The chart
degree of the second summand then bounds its multiplier even in the presence
of a common factor at infinity. -/
private theorem formGcd_mul_decomp_aux (hf : f ≠ 0) (hh : h ≠ 0)
    (ha : f.natDegree ≤ a) (hb : h.natDegree ≤ b) (haD : a ≤ D)
    (hinf : b - h.natDegree ≤ a - f.natDegree)
    (hs : a + b ≤ D + 1 + formGcdDegree a f b h)
    (Q : K[X]) (hQ : Q.natDegree ≤ D - formGcdDegree a f b h) :
    ∃ r s : K[X], r.natDegree ≤ D - a ∧ s.natDegree ≤ D - b ∧
      gcd f h * Q = f * r + h * s := by
  have hg : gcd f h ≠ 0 := gcd_ne_zero_of_left hf
  obtain ⟨u, hu⟩ := gcd_dvd_left f h
  obtain ⟨v, hv⟩ := gcd_dvd_right f h
  have hv' : v ≠ 0 := by rintro rfl; exact hh (hv.trans (mul_zero _))
  have hvd : h.natDegree = (gcd f h).natDegree + v.natDegree := by
    conv_lhs => rw [hv, natDegree_mul hg hv']
  have huv : f * v = h * u := by
    calc
      _ = gcd f h * u * v := congrArg (· * v) hu
      _ = gcd f h * v * u := by ring
      _ = h * u := congrArg (· * u) hv.symm
  have hgD := (formGcdDegree_le_left (b := b) (h := h) hf ha).trans haD
  simp only [formGcdDegree, min_eq_right hinf] at hs hQ hgD
  obtain ⟨x, y, hxy⟩ := exists_gcd_eq_mul_add_mul f h
  let r := (x * Q) % v
  let s := u * ((x * Q) / v) + y * Q
  have he : gcd f h * Q = f * r + h * s := by
    calc
      _ = f * (x * Q) + h * (y * Q) := by rw [hxy]; ring
      _ = f * (r + v * ((x * Q) / v)) + h * (y * Q) := by
        rw [show r + v * ((x * Q) / v) = x * Q from EuclideanDomain.mod_add_div _ _]
      _ = f * r + h * s := by
        rw [mul_add f, ← mul_assoc f v, huv]
        unfold s
        ring
  have hr : r.natDegree ≤ D - a := by
    by_cases hr : r = 0
    · simp [hr]
    have : r.natDegree < v.natDegree := natDegree_lt_natDegree hr (degree_mod_lt _ hv')
    omega
  refine ⟨r, s, hr, ?_, he⟩
  by_cases hs' : s = 0
  · simp [hs']
  have hd : (h * s).natDegree ≤ D - (b - h.natDegree) := by
    rw [show h * s = gcd f h * Q - f * r by rw [he, add_sub_cancel_left]]
    apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
  rw [natDegree_mul hh hs'] at hd
  omega

/-- Degree-bounded Bézout decomposition over an arbitrary field, including
the boundary where the homogeneous lcm has degree exactly D + 1. -/
theorem formGcd_mul_decomp (hf : f ≠ 0) (hh : h ≠ 0)
    (ha : f.natDegree ≤ a) (hb : h.natDegree ≤ b) (haD : a ≤ D) (hbD : b ≤ D)
    (hs : a + b ≤ D + 1 + formGcdDegree a f b h)
    (Q : K[X]) (hQ : Q.natDegree ≤ D - formGcdDegree a f b h) :
    ∃ r s : K[X], r.natDegree ≤ D - a ∧ s.natDegree ≤ D - b ∧
      gcd f h * Q = f * r + h * s := by
  rcases le_total (b - h.natDegree) (a - f.natDegree) with hi | hi
  · exact formGcd_mul_decomp_aux hf hh ha hb haD hi hs Q hQ
  rw [formGcdDegree_comm a f b h] at hs hQ
  obtain ⟨s, r, hs', hr, he⟩ :=
    formGcd_mul_decomp_aux hh hf hb ha hbD hi (by omega) Q hQ
  exact ⟨r, s, hr, hs', by rw [gcd_comm f h, he, add_comm]⟩
end Field

variable {D a b : ℕ} {c : ℕ → ℂ} {f h : ℂ[X]}

theorem ordAt_formGcd (hf : f ≠ 0) (hh : h ≠ 0) (p : P1) :
    ordAt (formGcdDegree a f b h) (gcd f h) p = min (ordAt a f p) (ordAt b h p) := by
  cases p with
  | none => simp [ordAt, formGcdDegree]
  | some z =>
    simp only [ordAt]
    have he (n : ℕ) : n ≤ rootMultiplicity z (gcd f h) ↔
        n ≤ min (rootMultiplicity z f) (rootMultiplicity z h) := by
      rw [le_min_iff, le_rootMultiplicity_iff hf, le_rootMultiplicity_iff hh,
        le_rootMultiplicity_iff (gcd_ne_zero_of_left hf), dvd_gcd_iff]
    exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)

theorem formGcd_dvd_left (hf : f ≠ 0) (hh : h ≠ 0) (ha : f.natDegree ≤ a) :
    FormDvd (formGcdDegree a f b h) (gcd f h) a f := by
  apply (formDvd_iff_ordAt (formGcdDegree_le_left hf ha) (gcd_ne_zero_of_left hf)
    (Nat.le_add_right _ _) hf ha).mpr
  intro p
  rw [ordAt_formGcd hf hh]
  exact min_le_left _ _

theorem formGcd_dvd_right (hf : f ≠ 0) (hh : h ≠ 0) (hb : h.natDegree ≤ b) :
    FormDvd (formGcdDegree a f b h) (gcd f h) b h := by
  rw [formGcdDegree_comm, gcd_comm f h]
  exact formGcd_dvd_left hh hf hb

/-- The homogeneous gcd of two annihilators annihilates whenever their
homogeneous lcm has degree at most D + 1. -/
theorem Annihilates.gcd (hfa : Annihilates D c a f) (hhb : Annihilates D c b h)
    (hf : f ≠ 0) (hh : h ≠ 0) (hs : a + b ≤ D + 1 + formGcdDegree a f b h) :
    Annihilates D c (formGcdDegree a f b h) (GCDMonoid.gcd f h) := by
  refine ⟨(formGcdDegree_le_left hf hfa.2.1).trans hfa.1, Nat.le_add_right _ _, ?_⟩
  intro Q hQ
  obtain ⟨r, s, hr, hs', he⟩ :=
    formGcd_mul_decomp hf hh hfa.2.1 hhb.2.1 hfa.1 hhb.1 hs Q hQ
  rw [he, ← pairMap_apply, map_add, pairMap_apply, pairMap_apply, hfa.2.2 _ hr, hhb.2.2 _ hs',
      add_zero]

end SpechtRankExponents
