module

public import SpechtRankExponents.RisingGap

/-! The differential identity forces a gap just below the truncation.
The chart degree of the annihilator is then small enough to make
the boundary term vanish on the entire shorter window. -/
@[expose] public section
noncomputable section
open Polynomial
open scoped Classical

namespace SpechtRankExponents

def risingRoots (L : ℂ) (g : ℂ[X]) : Finset ℂ :=
  (g.roots.toFinset.erase 0).erase L

def risingRadical (L : ℂ) (g : ℂ[X]) : ℂ[X] :=
  ∏ z ∈ risingRoots L g, (X - C z)

variable {L a b z : ℂ} {D J k : ℕ} {g : ℂ[X]}

theorem mem_risingRoots (hg : g ≠ 0) :
    z ∈ risingRoots L g ↔ z ≠ L ∧ z ≠ 0 ∧ g.IsRoot z := by
  simp [risingRoots, mem_roots hg]

theorem risingRadical_ne_zero (L : ℂ) (g : ℂ[X]) : risingRadical L g ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun z _ => X_sub_C_ne_zero z

theorem risingRadical_natDegree (L : ℂ) (g : ℂ[X]) :
    (risingRadical L g).natDegree = (risingRoots L g).card := by
  rw [risingRadical, natDegree_prod _ _ (fun z _ => X_sub_C_ne_zero z)]
  simp

theorem risingRadical_roots :
    (risingRadical L g).IsRoot z ↔ z ∈ risingRoots L g := by
  simp [IsRoot.def, risingRadical, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem risingRadical_covers (hg : g ≠ 0) (z : ℂ) (hz : g.IsRoot z) :
    z = 0 ∨ ((X - C L) * risingRadical L g).IsRoot z := by
  by_cases h : z = 0
  · exact Or.inl h
  right
  rw [IsRoot.def, eval_mul, mul_eq_zero, ← IsRoot.def, ← IsRoot.def,
    risingRadical_roots, mem_risingRoots hg]
  by_cases h' : z = L
  · left; simp [h']
  exact Or.inr ⟨h',h,hz⟩

theorem risingRadical_at_zero (L : ℂ) (g : ℂ[X]) :
    ¬(risingRadical L g).IsRoot 0 := by
  rw [risingRadical_roots]
  simp [risingRoots]

theorem rising_derivative_multiple (L : ℂ) (hg : g ≠ 0) :
    ∃ H : ℂ[X], H.natDegree ≤ (risingRoots L g).card + 1 ∧
      X * (X - C L) * derivative g * risingRadical L g = H * g := by
  obtain ⟨H,hH,he⟩ := euler_multiple hg
    (mul_ne_zero (X_sub_C_ne_zero L) (risingRadical_ne_zero L g)) (risingRadical_covers hg)
  rw [natDegree_mul (X_sub_C_ne_zero _) (risingRadical_ne_zero _ _),
    natDegree_X_sub_C, risingRadical_natDegree] at hH
  exact ⟨H,by omega,by rw [← he]; ring⟩

theorem rising_annihilator_identity (hb : rising b J ≠ 0)
    (han : Annihilates D (risingSeq L a b J) k g)
    (Q : ℂ[X]) (hQ : Q.natDegree < D - k) :
    pair (risingSeq L a b J) (X * (X - C L) * derivative g * Q) =
      -L * (a+J) * risingSeq L a b J J * (g * Q).coeff J := by
  let f := X * (X - C L) * derivative Q + (C b * X - C (L*a)) * Q
  have hf : f.natDegree ≤ D-k := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · by_cases h : derivative Q = 0
      · simp [h]
      have h' := derivative_ne_zero.mp h
      have hdeg := natDegree_derivative_le Q
      have hp : (X * (X - C L)).natDegree ≤ 2 :=
        natDegree_mul_le.trans (by simp)
      exact natDegree_mul_le.trans (by omega)
    · have hp : (C b * X - C (L*a)).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by rw [natDegree_C]; omega))
      exact natDegree_mul_le.trans (by omega)
  have he : X * (X - C L) * derivative (g * Q) + (C b * X - C (L*a)) * (g * Q) =
      X * (X - C L) * derivative g * Q + g * f := by
    rw [derivative_mul]
    unfold f
    ring
  have h := rising_pair_derivative L a hb (g * Q)
  rw [he, ← pairMap_apply, map_add, pairMap_apply, pairMap_apply, han.2.2 _ hf, add_zero] at h
  exact h

theorem rising_annihilator_gap (hL : L ≠ 0) (ha : rising a (J+1) ≠ 0)
    (hb : rising b J ≠ 0) (hg : g ≠ 0) (han : Annihilates D (risingSeq L a b J) k g)
    (j : ℕ) (hj : j ≤ J) (hwin : J + (risingRoots L g).card < j + (D-k)) :
    (g * risingRadical L g).coeff j = 0 := by
  obtain ⟨H,hH,he⟩ := rising_derivative_multiple L hg
  have hdeg : (risingRadical L g * X ^ (J-j)).natDegree < D-k := by
    apply lt_of_le_of_lt natDegree_mul_le
    rw [risingRadical_natDegree, natDegree_X_pow]
    omega
  have he' := rising_annihilator_identity hb han _ hdeg
  have hvan : pair (risingSeq L a b J) (H * g * X ^ (J-j)) = 0 := by
    rw [mul_comm H, mul_assoc]
    apply han.2.2
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    omega
  rw [← mul_assoc, he, hvan, ← mul_assoc g, coeff_mul_X_pow', ite_eq_left (by omega),
    show J-(J-j)=j by omega] at he'
  have hu := risingSeq_ne_zero hL ha hb (le_refl J)
  rw [rising_succ] at ha
  exact (mul_eq_zero.mp he'.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hL) (right_ne_zero_of_mul ha)) hu)

/-- In the low-order case the full chart degree plus the entire window
fits below the truncation index, even if some roots are at infinity. -/
theorem rising_annihilator_support (hL : L ≠ 0) (ha : rising a (J+1) ≠ 0)
    (hb : rising b J ≠ 0) (hg : g ≠ 0) (han : Annihilates D (risingSeq L a b J) k g)
    (hn : 2 * (risingRoots L g).card + 1 ≤ D-k)
    (hord : ordAt k g (some 0) ≤ J) : g.natDegree + (D-k) ≤ J := by
  let B := risingRadical L g
  let A := (X - C L) * B
  have hB := risingRadical_ne_zero L g
  have hB₀ := risingRadical_at_zero L g
  have hA : A.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp [A, B, hL, show (risingRadical L g).eval 0 ≠ 0 from hB₀]
  have hroot : ∀ z, (g * B).IsRoot z → z = 0 ∨ A.IsRoot z := by
    intro z hz
    rw [IsRoot.def, eval_mul, mul_eq_zero, ← IsRoot.def, ← IsRoot.def] at hz
    rcases hz with hz | hz
    · exact risingRadical_covers hg _ hz
    · exact Or.inr (by simp [A, IsRoot.def.mp hz])
  have ht : (g * B).natTrailingDegree ≤ J := by
    have hr : rootMultiplicity 0 (g * B) ≤ J := by
      rw [rootMultiplicity_mul (mul_ne_zero hg hB), rootMultiplicity_eq_zero hB₀, add_zero]
      exact hord
    simpa [rootMultiplicity_eq_natTrailingDegree] using hr
  have hdeg : A.natDegree ≤ D-k-(risingRoots L g).card := by
    unfold A B
    rw [natDegree_mul (X_sub_C_ne_zero _) hB, natDegree_X_sub_C, risingRadical_natDegree]
    omega
  have hs := gap_ends_support (mul_ne_zero hg hB) hA hroot ht hdeg
    (fun j hj hw => rising_annihilator_gap hL ha hb hg han j hj (by omega))
  rw [natDegree_mul hg hB, risingRadical_natDegree] at hs
  omega

end SpechtRankExponents
