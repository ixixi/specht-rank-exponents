module

public import SpechtRankExponents.SparseFinite

/-! Sharpness for arbitrary positive step and multiplicity,
including padding by zero coefficients at both ends. -/
@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace SpechtRankExponents

variable {r m D k n : ℕ} {g : ℂ[X]} {c : ℕ → ℂ}

/-- A binomial sequence on the residue class r-1. -/
def sparseBinomial (r m j : ℕ) : ℂ :=
  if (j+1) % r = 0 then ((j/r).choose (m-1) : ℂ) else 0

theorem sparseBinomial_selected (hr : 0 < r) (m a : ℕ) :
    sparseBinomial r m (r*a+r-1) = (a.choose (m-1) : ℂ) := by
  have h₁ : (r*a+r-1+1) % r = 0 := by
    rw [Nat.sub_add_cancel (by omega), ← Nat.mul_succ, Nat.mul_mod_right]
  have h₂ : (r*a+r-1)/r = a := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm a r]; omega
    · rw [Nat.mul_comm (a+1) r, Nat.mul_succ]; omega
  rw [sparseBinomial, ite_eq_left h₁, h₂]

theorem sparseBinomial_step (hr : 0 < r) (m j : ℕ) :
    sparseBinomial r (m+2) (j+r) - sparseBinomial r (m+2) j =
      sparseBinomial r (m+1) j := by
  simp only [sparseBinomial, show j+r+1 = j+1+r by omega, Nat.add_mod_right,
    Nat.add_div_right _ hr, Nat.add_sub_cancel]
  split
  · change (((j/r).succ.choose m.succ:ℕ):ℂ) - ((j/r).choose m.succ:ℂ) = _
    rw [Nat.choose_succ_succ, Nat.cast_add, add_sub_cancel_right]
  · simp

theorem pair_shift (c : ℕ → ℂ) (r : ℕ) (F : ℂ[X]) :
    pair c (X^r * F) = pair (fun i => c (i+r)) F := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [mul_add, ← pairMap_apply, map_add, pairMap_apply, pairMap_apply,
      hf, hg, ← pairMap_apply _ (f+g), map_add, pairMap_apply, pairMap_apply]
  | monomial j u =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_add, pair_C_mul,
      pair_X_pow, pair_C_mul, pair_X_pow, Nat.add_comm]

theorem pair_step_difference (c : ℕ → ℂ) (r : ℕ) (F : ℂ[X]) :
    pair c ((X^r-1) * F) = pair (fun i => c (i+r) - c i) F := by
  rw [sub_mul, one_mul, ← pairMap_apply, map_sub, pairMap_apply, pairMap_apply,
    pair_shift, pair_range _ (le_refl F.natDegree), pair_range _ (le_refl F.natDegree),
    pair_range _ (le_refl F.natDegree), ← Finset.sum_sub_distrib]
  simp only [mul_sub]

/-- All m-th differences vanish, with no upper cut-off on the shift. -/
theorem sparseBinomial_pair (hr : 0 < r) (hm : 0 < m) (Q : ℂ[X]) :
    pair (sparseBinomial r m) ((X^r-1)^m * Q) = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  clear hm
  induction m with
  | zero =>
    rw [pow_one, pair_step_difference, pair_range _ (le_refl Q.natDegree)]
    apply sum_eq_zero
    intro i _
    simp [sparseBinomial, show i+r+1=i+1+r by omega, Nat.add_mod_right]
  | succ m ih =>
    rw [pow_succ', mul_assoc, pair_step_difference]
    simpa only [sparseBinomial_step hr] using ih

theorem sparseBinomial_card (hr : 0 < r) (hm : 0 < m) (D : ℕ) :
    (coeffSupport D (sparseBinomial r m)).card = (D+1)/r + 1 - m := by
  rw [← Nat.card_Icc]
  symm
  apply card_bij' (fun a _ => r*a-1) (fun i _ => (i+1)/r)
  · intro a ha
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp ha
    have h₃ := (Nat.le_div_iff_mul_le hr).mp h₂
    rw [Nat.mul_comm] at h₃
    apply mem_coeffSupport.mpr
    refine ⟨by omega, ?_⟩
    rw [show r*a-1 = r*(a-1)+r-1 by rw [← Nat.mul_succ, show (a-1).succ = a by omega],
      sparseBinomial_selected hr]
    exact_mod_cast Nat.choose_ne_zero (by omega : m-1 ≤ a-1)
  · intro i hi
    obtain ⟨hi,hc⟩ := mem_coeffSupport.mp hi
    apply mem_Icc.mpr
    refine ⟨?_,Nat.div_le_div_right (by omega)⟩
    rw [sparseBinomial] at hc
    split at hc
    · rename_i he
      have ht : m-1 ≤ i/r := by
        by_contra! h
        simp [Nat.choose_eq_zero_of_lt h] at hc
      have hdiv := Nat.mod_add_div (i+1) r
      rw [he, zero_add] at hdiv
      have hlow := (Nat.le_div_iff_mul_le hr).mp ht
      have hlt : m-1 < (i+1)/r := by
        by_contra! h
        have hmul := Nat.mul_le_mul_left r h
        rw [Nat.mul_comm (m-1)] at hlow
        omega
      omega
    · exact (hc rfl).elim
  · intro a ha
    have hp := Nat.mul_pos hr (hm.trans_le (mem_Icc.mp ha).1)
    rw [Nat.sub_add_cancel hp, Nat.mul_div_cancel_left _ hr]
  · intro i hi
    have hc := (mem_coeffSupport.mp hi).2
    rw [sparseBinomial] at hc
    split at hc
    · rename_i he
      have h := Nat.mod_add_div (i+1) r
      rw [he, zero_add] at h
      omega
    · exact (hc rfl).elim

/-- The padded list has D+1 occupied or unoccupied positions between
the two zero blocks. The right block length is fixed by the new window. -/
def sparsePad (D e : ℕ) (c : ℕ → ℂ) (i : ℕ) : ℂ :=
  if e ≤ i ∧ i ≤ D+e then c (i-e) else 0

theorem sparsePad_annihilates (ha : Annihilates D c k g) (e f : ℕ) :
    Annihilates (D+e+f) (sparsePad D e c) (k+e+f) (X^e * g) := by
  obtain ⟨hk,hgk,ha⟩ := ha
  refine ⟨by omega, natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega), ?_⟩
  intro Q hQ
  have hd : (g * Q).natDegree ≤ D := natDegree_mul_le.trans (by omega)
  rw [mul_assoc, pair_shift, pair_range _ hd, ← ha Q (by omega), pair_range _ hd]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [sparsePad, ite_eq_left (by omega), Nat.add_sub_cancel]

theorem sparsePad_card (D e f : ℕ) (c : ℕ → ℂ) :
    (interiorSupport (D+e+f) e f (sparsePad D e c)).card = (coeffSupport D c).card := by
  have he : interiorSupport (D+e+f) e f (sparsePad D e c) =
      (coeffSupport D c).image (fun i => i+e) := by
    ext i
    rw [mem_interiorSupport, mem_image]
    constructor
    · rintro ⟨hi,hD,hc⟩
      rw [sparsePad, ite_eq_left (by omega)] at hc
      exact ⟨i-e,mem_coeffSupport.mpr ⟨by omega,hc⟩,by omega⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨hj,hc⟩ := mem_coeffSupport.mp hj
      refine ⟨by omega, by omega, ?_⟩
      rw [sparsePad, ite_eq_left (by omega), Nat.add_sub_cancel]
      exact hc
  rw [he, card_image_of_injective _ (fun _ _ => Nat.add_right_cancel)]

theorem sparsePad_same_support (D e f : ℕ) (c : ℕ → ℂ) :
    coeffSupport (D+e+f) (sparsePad D e c) =
      interiorSupport (D+e+f) e f (sparsePad D e c) := by
  refine Subset.antisymm ?_ interiorSupport_subset
  intro i hi
  have hc := (mem_coeffSupport.mp hi).2
  refine mem_interiorSupport.mpr ⟨?_,?_,hc⟩ <;>
    rw [sparsePad] at hc <;> split at hc <;> first | omega | exact (hc rfl).elim

theorem sparsePower_degree (r m : ℕ) :
    ((X^r-1:ℂ[X])^m).natDegree = r*m := by
  rw [natDegree_pow, ← map_one (C : ℂ →+* ℂ[X]), natDegree_X_pow_sub_C, Nat.mul_comm]

theorem sparsePower_annihilates (hr : 0 < r) (hm : 0 < m) (hk : r*m ≤ D) :
    Annihilates D (sparseBinomial r m) (r*m) ((X^r-1)^m) :=
  ⟨hk,(sparsePower_degree _ _).le,fun Q _ => sparseBinomial_pair hr hm Q⟩

theorem sparsePower_roots (hr : 0 < r) (hm : 0 < m) (e f : ℕ) :
    let k := r*m+e+f
    let g := X^e * (X^r-1:ℂ[X])^m
    g ≠ 0 ∧ ordAt k g (some 0) = e ∧ ordAt k g none = f ∧
      ((centers k g).filter (fun p => p ≠ some 0 ∧ p ≠ none)).card = r := by
  let B := (X^r-1:ℂ[X])
  have hB : B ≠ 0 := by simpa [B] using X_pow_sub_C_ne_zero hr (1 : ℂ)
  have h₀ : ¬ B.IsRoot 0 := by simp [B, IsRoot.def, zero_pow hr.ne']
  have hn := mul_ne_zero (pow_ne_zero e (X_ne_zero (R := ℂ))) (pow_ne_zero m hB)
  dsimp only
  refine ⟨hn,?_,?_,?_⟩
  · have hz : ¬ (B^m).IsRoot 0 := by
      rw [IsRoot.def, eval_pow]
      exact pow_ne_zero _ h₀
    rw [ordAt, rootMultiplicity_mul hn, rootMultiplicity_eq_zero hz, add_zero]
    simpa using rootMultiplicity_X_sub_C_pow (0:ℂ) e
  · rw [ordAt, natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hB),
      natDegree_X_pow, sparsePower_degree]
    omega
  · rw [nonzero_centers_card _ hn]
    have hroots : risingRoots 0 (X^e * B^m) = B.roots.toFinset := by
      ext z
      rw [mem_risingRoots hn, Multiset.mem_toFinset, mem_roots hB]
      constructor
      · rintro ⟨hz,_,h⟩
        rw [IsRoot.def, eval_mul, eval_pow, eval_X, eval_pow] at h
        by_contra h'
        exact mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ h') h
      · intro hz
        have hne : z ≠ 0 := by rintro rfl; exact h₀ hz
        refine ⟨hne,hne,?_⟩
        rw [IsRoot.def, eval_mul, eval_pow m, IsRoot.def.mp hz, zero_pow hm.ne', mul_zero]
    have hsep : B.Separable := by
      simpa [B] using separable_X_pow_sub_C (1:ℂ) (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0) one_ne_zero
    rw [hroots, Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      IsAlgClosed.card_roots_eq_natDegree]
    simpa [B] using (natDegree_X_pow_sub_C (n := r) (r := (1:ℂ)))

theorem sparse_integer_bound (hr : 0 < r) (D k w : ℕ) :
    D+1-k < r*w ↔ (D+1-k)/r+1 ≤ w := by
  rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hr, Nat.mul_comm w r]

/-- The integer lower bound is attained for every r,m,n in this family.
The additional unit in the strict inequality is attained precisely in
the indicated residue class. Padding does not affect either assertion. -/
theorem sparsePower_sharp (hr : 0 < r) (hm : 0 < m) (hn : r*m+1 ≤ n) (e f : ℕ) :
    let D := n-1+e+f
    let k := r*m+e+f
    let g := X^e * (X^r-1:ℂ[X])^m
    let c := sparsePad (n-1) e (sparseBinomial r m)
    let w := (interiorSupport D e f c).card
    g ≠ 0 ∧ Annihilates D c k g ∧ ordAt k g (some 0) = e ∧ ordAt k g none = f ∧
      ((centers k g).filter (fun p => p ≠ some 0 ∧ p ≠ none)).card = r ∧
      (coeffSupport D c).card = w ∧ w = n/r-m+1 ∧ w = (D+1-k)/r+1 ∧
      (r*w = D+2-k ↔ n % r = r-1) := by
  obtain ⟨hg,he,hf,hc⟩ := sparsePower_roots hr hm e f
  have ha := sparsePower_annihilates hr hm (show r*m ≤ n-1 by omega)
  refine ⟨hg,sparsePad_annihilates ha e f,he,hf,hc,?_,?_⟩
  · rw [sparsePad_same_support]
  rw [sparsePad_card, sparseBinomial_card hr hm, Nat.sub_add_cancel (by omega)]
  have hle : m ≤ n/r := (Nat.le_div_iff_mul_le hr).mpr (by rw [Nat.mul_comm]; omega)
  refine ⟨by omega,?_,?_⟩
  · rw [show n-1+e+f+1-(r*m+e+f) = n-r*m by omega, Nat.sub_mul_div]
    omega
  · rw [show n/r+1-m=n/r-m+1 by omega, Nat.mul_add, Nat.mul_one,
      Nat.mul_sub_left_distrib]
    have := Nat.mul_le_mul_left r hle
    have := Nat.div_add_mod n r
    omega

end SpechtRankExponents
