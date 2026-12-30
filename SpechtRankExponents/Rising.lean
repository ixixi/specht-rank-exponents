module

public import SpechtRankExponents.RisingSupport
public import SpechtRankExponents.MinimalGcd

/-! Annihilators of truncated rising-factorial ratios. A homogeneous gcd
lowers the formal degree without increasing the number of other roots. -/
@[expose] public section
noncomputable section
open Polynomial
open scoped Classical

namespace SpechtRankExponents

variable {L a b : ℂ} {D J k : ℕ} {g : ℂ[X]}

private theorem two_root_product (L : ℂ) (s : Multiset ℂ)
    (hs : ∀ z ∈ s, z = 0 ∨ z = L) :
    ∃ e h : ℕ, (s.map fun z => X - C z).prod = X ^ e * (X - C L)^h := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | cons z s ih =>
    obtain ⟨e,h,he⟩ := ih fun w hw => hs w (Multiset.mem_cons.mpr (Or.inr hw))
    rw [Multiset.map_cons, Multiset.prod_cons, he]
    rcases hs z (by simp) with rfl | rfl
    · exact ⟨e+1,h,by rw [map_zero, sub_zero, pow_succ]; ring⟩
    · exact ⟨e,h+1,by rw [pow_succ]; ring⟩

theorem rising_pair_ne_zero (hL : L ≠ 0) (ha : rising a (J+1) ≠ 0)
    (hb : rising b J ≠ 0) (hba : rising (b-a) J ≠ 0) (hg : g ≠ 0)
    (hdeg : g.natDegree ≤ J) (hroots : risingRoots L g = ∅) :
    pair (risingSeq L a b J) g ≠ 0 := by
  have hs : ∀ z ∈ g.roots, z = 0 ∨ z = L := by
    intro z hz
    by_contra! hn
    have hz' : z ∈ risingRoots L g :=
      (mem_risingRoots hg).mpr ⟨hn.2,hn.1,(mem_roots hg).mp hz⟩
    simp [hroots] at hz'
  obtain ⟨e,h,he⟩ := two_root_product L g.roots hs
  have hp := (IsAlgClosed.splits g).eq_prod_roots
  rw [he] at hp
  have hlc := leadingCoeff_ne_zero.mpr hg
  have heh : e+h ≤ J := by
    rw [hp,natDegree_C_mul hlc,
      natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_sub_C_ne_zero L)),
      natDegree_X_pow, natDegree_pow, natDegree_X_sub_C, mul_one] at hdeg
    exact hdeg
  rw [hp, pair_C_mul, rising_pair_two_roots L a hb heh]
  exact mul_ne_zero hlc (div_ne_zero
    (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ hL) (pow_ne_zero _ (neg_ne_zero.mpr hL)))
      (rising_ne_zero_of_le ha (by omega))) (rising_ne_zero_of_le hba (by omega)))
    (rising_ne_zero_of_le hb heh))

theorem rising_derivative_annihilates (hb : rising b J ≠ 0)
    (han : Annihilates D (risingSeq L a b J) k g) (hk : k < D)
    (hs : g.natDegree + (D-k) ≤ J) :
    Annihilates D (risingSeq L a b J) (k+1) (X * (X - C L) * derivative g) := by
  refine ⟨hk,?_,?_⟩
  · by_cases hd : derivative g = 0
    · simp [hd]
    have h' := derivative_ne_zero.mp hd
    have hdeg := natDegree_derivative_le g
    have hp : (X * (X - C L)).natDegree ≤ 2 := natDegree_mul_le.trans (by simp)
    have := han.2.1
    exact natDegree_mul_le.trans (by omega)
  · intro Q hQ
    rw [rising_annihilator_identity hb han Q (by omega),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le (by omega)), mul_zero]

/-- The derivative gcd removes precisely one copy of every root other than
0, L, and infinity. Its formal degree records the unchanged order at infinity. -/
theorem rising_gcd_degree (L : ℂ) (hg : g ≠ 0) (hgk : g.natDegree ≤ k)
    (hpos : 0 < g.natDegree) :
    formGcdDegree k g (k+1) (X * (X - C L) * derivative g) +
      (risingRoots L g).card = k := by
  let p : ℂ[X] := X * (X - C L)
  let d := p * derivative g
  have hp : p ≠ 0 := mul_ne_zero X_ne_zero (X_sub_C_ne_zero L)
  have hdg := derivative_ne_zero.mpr hpos.ne'
  have hd := mul_ne_zero hp hdg
  have hdeg : d.natDegree = g.natDegree + 1 := by
    unfold d p
    rw [natDegree_mul hp hdg, natDegree_X_mul (X_sub_C_ne_zero L),
      natDegree_X_sub_C, natDegree_derivative]
    omega
  have hf : gcd g d ≠ 0 := gcd_ne_zero_of_left hg
  have hdvd : g ∣ gcd g d * risingRadical L g := by
    obtain ⟨H,_,he⟩ := rising_derivative_multiple L hg
    obtain ⟨x,y,hxy⟩ := exists_gcd_eq_mul_add_mul g d
    rw [hxy, add_mul, mul_right_comm d y]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_left (show g ∣ d * risingRadical L g from
        ⟨H,he.trans (mul_comm H g)⟩) _)
  have hlow := natDegree_le_of_dvd hdvd (mul_ne_zero hf (risingRadical_ne_zero L g))
  rw [natDegree_mul hf (risingRadical_ne_zero L g), risingRadical_natDegree] at hlow
  obtain ⟨q,hq⟩ := gcd_dvd_left g d
  have hq' : q ≠ 0 := by rintro rfl; rw [hq, mul_zero] at hg; contradiction
  have heq : g.natDegree = (gcd g d).natDegree + q.natDegree := by
    conv_lhs => rw [hq,natDegree_mul hf hq']
  have hsub : risingRoots L g ⊆ q.roots.toFinset := by
    intro z hz
    obtain ⟨hzL,hz₀,hzg⟩ := (mem_risingRoots hg).mp hz
    have hm := rootMultiplicity_le_rootMultiplicity_of_dvd hd (gcd_dvd_right g d) z
    have hzp : ¬p.IsRoot z := by simp [p,hz₀,sub_ne_zero.mpr hzL]
    rw [rootMultiplicity_mul hd,rootMultiplicity_eq_zero hzp,
      derivative_rootMultiplicity_of_root hzg] at hm
    have hsum : rootMultiplicity z g =
        rootMultiplicity z (gcd g d) + rootMultiplicity z q := by
      conv_lhs => rw [hq, rootMultiplicity_mul (mul_ne_zero hf hq')]
    have := (rootMultiplicity_pos hg).mpr hzg
    rw [Multiset.mem_toFinset, mem_roots hq', ← rootMultiplicity_pos hq']
    omega
  have hhigh := (Finset.card_le_card hsub).trans
    (q.roots.toFinset_card_le.trans q.card_roots')
  change formGcdDegree k g (k+1) d + (risingRoots L g).card = k
  unfold formGcdDegree
  omega

/-- If a root other than 0 and L is present, differentiating and taking
the homogeneous gcd produces a proper annihilating divisor. -/
theorem rising_descent (hb : rising b J ≠ 0) (hg : g ≠ 0)
    (han : Annihilates D (risingSeq L a b J) k g)
    (hn : 2 * (risingRoots L g).card + 1 ≤ D-k) (hs : g.natDegree + (D-k) ≤ J)
    (hroots : (risingRoots L g).Nonempty) :
    ∃ j < k, ∃ f : ℂ[X], f ≠ 0 ∧ f ∣ g ∧ Annihilates D (risingSeq L a b J) j f := by
  obtain ⟨z,hz⟩ := hroots
  have hpos := natDegree_pos_iff_degree_pos.mpr
    (degree_pos_of_root hg ((mem_risingRoots hg).mp hz).2.2)
  have he := rising_gcd_degree L hg han.2.1 hpos
  have hr := Finset.card_pos.mpr (show (risingRoots L g).Nonempty from ⟨z,hz⟩)
  let d := X * (X - C L) * derivative g
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero X_ne_zero (X_sub_C_ne_zero L))
    (derivative_ne_zero.mpr hpos.ne')
  change formGcdDegree k g (k+1) d + (risingRoots L g).card = k at he
  refine ⟨formGcdDegree k g (k+1) d,by omega,gcd g d,gcd_ne_zero_of_left hg,
    gcd_dvd_left _ _,?_⟩
  apply han.gcd (rising_derivative_annihilates hb han (by omega) hs) hg hd
  change k+(k+1) ≤ D+1+formGcdDegree k g (k+1) d
  omega

/-- Finite obstruction for a truncated rising-factorial ratio.
The count omits infinity, 0, and the scale L. -/
theorem rising_annihilator_order
    (h : L * rising a (J+1) * rising b J * rising (b-a) J ≠ 0)
    (hg : g ≠ 0) (han : Annihilates D (risingSeq L a b J) k g)
    (hn : 2 * (risingRoots L g).card + 1 ≤ D-k) :
    J < ordAt k g (some 0) := by
  have hba := right_ne_zero_of_mul h
  have hb := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hLa := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hL := left_ne_zero_of_mul hLa
  have ha := right_ne_zero_of_mul hLa
  induction k using Nat.strong_induction_on generalizing g with
  | h k ih =>
    by_contra! hord
    have hs := rising_annihilator_support hL ha hb hg han hn hord
    rcases (risingRoots L g).eq_empty_or_nonempty with hroots | hroots
    · have hp := han.2.2 1 (by simp)
      rw [mul_one] at hp
      exact rising_pair_ne_zero hL ha hb hba hg (by omega) hroots hp
    obtain ⟨j,hj,f,hf,hfg,hfa⟩ := rising_descent hb hg han hn hs hroots
    have hsub : risingRoots L f ⊆ risingRoots L g := by
      intro z hz
      obtain ⟨hzL,hz₀,hzf⟩ := (mem_risingRoots hf).mp hz
      exact (mem_risingRoots hg).mpr ⟨hzL,hz₀,(rootMultiplicity_pos hg).mp
        (lt_of_lt_of_le ((rootMultiplicity_pos hf).mpr hzf)
          (rootMultiplicity_le_rootMultiplicity_of_dvd hg hfg z))⟩
    have := Finset.card_le_card hsub
    exact (ih j hj hf hfa (by omega)).not_ge
      ((rootMultiplicity_le_rootMultiplicity_of_dvd hg hfg 0).trans hord)

end SpechtRankExponents
