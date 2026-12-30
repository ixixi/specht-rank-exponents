module

public import SpechtRankExponents.ValResidue

/-! A valuation window for a product of coefficients at different indices. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {P : K[X]} {d m N l r : ℕ} {t A : Γ}

namespace Window

/-- The cut need not belong to the support. Use its last predecessor in the
support, which gives the same two sets of nonzero coefficients. -/
theorem face_at_cut (v : Valuation K Γ) {u : ℕ} (hd : P.natDegree ≤ d)
    (hu : ∃ j ≤ u, P.coeff j ≠ 0) (hdeg : u < P.natDegree) :
    ∃ (t A : Γ) (l r : ℕ), 0 < t ∧ l ≤ u ∧ u < r ∧ Face v d.factorial t P A l r := by
  obtain ⟨j,hj,hj'⟩ := hu
  obtain ⟨k,hk,hmax⟩ := (P.support.filter (· ≤ u)).exists_max_image id
    ⟨j,mem_filter.mpr ⟨mem_support_iff.mpr hj',hj⟩⟩
  obtain ⟨hk',hku⟩ := mem_filter.mp hk
  obtain ⟨t,A,ht,hA,hb,hL,hR⟩ := supporting_weight v hd
    (mem_support_iff.mp hk') (hku.trans_lt hdeg)
  have hN := (Nat.factorial_pos d).ne'
  obtain ⟨l,r,hl,hr,hP⟩ := face_of_bound hN hA hb hL hR
  refine ⟨t,A,l,r,ht,hl.trans hku,?_,hP⟩
  have hr' : P.coeff r ≠ 0 := by
    intro hz
    have he := hP.right
    rw [weight, hz, map_zero, zero_pow hN, zero_mul] at he
    exact hA.ne he
  exact lt_of_not_ge fun h => hr.not_ge (hmax r (mem_filter.mpr ⟨mem_support_iff.mpr hr',h⟩))

/-- Bracket an arbitrary target between the two extremes of a power. -/
theorem Face.bracket_at (hP : Face v N t P A l r) (hN : N ≠ 0) (ht : 0 < t)
    (hv : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1)
    {H : ℕ} (hl : m*l ≤ H) (hr : H ≤ m*r) :
    ∃ j h, j ≤ H ∧ H ≤ h ∧ h ≤ j+P.natDegree ∧
      weight v N t (P^m) j = A^m ∧ weight v N t (P^m) h = A^m := by
  have hx : ∃ n, H ≤ n ∧ weight v N t (P^m) n = A^m :=
    ⟨m*r,hr,(hP.pow hN ht m).right⟩
  obtain ⟨h₁,h₂⟩ := Nat.find_spec hx
  rcases h₁.eq_or_lt with he | hlt
  · exact ⟨_,_,he.ge,he.le,Nat.le_add_right _ _,h₂,h₂⟩
  obtain ⟨j,hj,hgap,hj'⟩ := hP.previous hN ht hv (hl.trans_lt hlt) h₂
  exact ⟨j,_,le_of_not_gt (fun h => Nat.find_min hx hj ⟨h.le,hj'⟩),h₁,hgap,hj',h₂⟩

theorem Face.mixed_bound (hP : Face v N t P A l r) (hN : N ≠ 0) (ht : 0 < t)
    (i : Fin m → ℕ) {h : ℕ} (hh : weight v N t (P^m) h = A^m)
    (hdir : t^h ≤ t^(∑ j, i j)) :
    (∏ j, v (P.coeff (i j))) ≤ v ((P^m).coeff h) := by
  rw [← scale_le hN ht h]
  calc
    _ ≤ (∏ j, v (P.coeff (i j)))^N * t^(∑ j, i j) :=
      mul_le_mul_of_nonneg_left hdir zero_le
    _ = ∏ j, weight v N t P (i j) := by
      simp only [weight,prod_mul_distrib,prod_pow,prod_pow_eq_pow_sum]
    _ ≤ ∏ _j : Fin m, A := prod_le_prod₀ (fun _ _ => zero_le) (fun j _ => hP.bound (i j))
    _ = A^m := by rw [prod_const,card_univ,Fintype.card_fin]
    _ = _ := hh.symm

/-- The same witness works for the right-sided window under its extra conditions. -/
theorem mixed_window (v : Valuation K Γ) (hv : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1)
    (hd : P.natDegree ≤ d) (hm : 0 < m) (i : Fin m → ℕ) (hi : ∀ j, P.coeff (i j) ≠ 0) :
    ∃ h : ℕ, h ≤ m*d ∧ (∑ j, i j) ≤ h+d ∧ h ≤ (∑ j, i j)+d ∧
      (∏ j, v (P.coeff (i j))) ≤ v ((P^m).coeff h) ∧
      ((∀ j ≤ (∑ j, i j)/m, v (P.coeff j) < 1) → (∃ q, 1 ≤ v (P.coeff q)) →
        (∑ j, i j) ≤ h) := by
  let H := ∑ j, i j
  have hlim (j : Fin m) (_ : j ∈ univ) : i j ≤ P.natDegree :=
    le_natDegree_of_ne_zero (hi j)
  have hH : H ≤ m*P.natDegree := by
    simpa [H] using sum_le_sum hlim
  rcases hH.eq_or_lt with he | hdeg
  · have hall : ∀ j, i j = P.natDegree := fun j =>
      (sum_eq_sum_iff_of_le hlim).mp (by simpa [H] using he) j (mem_univ j)
    refine ⟨H,he.le.trans (Nat.mul_le_mul_left m hd),Nat.le_add_right _ _,
      Nat.le_add_right _ _,?_,fun _ _ => le_rfl⟩
    rw [he,coeff_pow_of_natDegree_le le_rfl,map_pow]
    simp [hall]
  have hu : ∃ j ≤ H/m, P.coeff j ≠ 0 := by
    obtain ⟨j,_,hmin⟩ := univ.exists_min_image i ⟨⟨0,hm⟩,mem_univ _⟩
    refine ⟨i j,(Nat.le_div_iff_mul_le hm).mpr ?_,hi j⟩
    rw [Nat.mul_comm]
    simpa [H] using sum_le_sum hmin
  obtain ⟨t,A,l,r,ht,hl,hr,hP⟩ := face_at_cut v hd hu
    ((Nat.div_lt_iff_lt_mul hm).mpr (by rwa [Nat.mul_comm P.natDegree]))
  have hN := (Nat.factorial_pos d).ne'
  have hl' := (Nat.mul_le_mul_left m hl).trans (Nat.mul_div_le H m)
  have hr' := (Nat.lt_mul_div_succ H hm).trans_le (Nat.mul_le_mul_left m hr)
  obtain ⟨j,h,hj,hh,hgap,hj',hh'⟩ := hP.bracket_at hN ht hv hl' hr'.le
  have hmdeg : m*r ≤ m*d := by
    have hne : P.coeff r ≠ 0 := by
      intro hz
      have he := hP.right
      rw [weight,hz,map_zero,zero_pow hN,zero_mul] at he
      exact hP.pos.ne he
    exact Nat.mul_le_mul_left _ ((le_natDegree_of_ne_zero hne).trans hd)
  change ∃ h, h ≤ m*d ∧ H ≤ h+d ∧ h ≤ H+d ∧ _ ∧ _
  rcases le_or_gt t 1 with hw | hw
  · refine ⟨h,((hP.pow hN ht m).inside h hh').2.trans hmdeg,by omega,by omega,
      hP.mixed_bound hN ht i hh' (pow_le_pow_of_le_one zero_le hw hh),fun _ _ => hh⟩
  · exact ⟨j,hj.trans (hH.trans (Nat.mul_le_mul_left m hd)),by omega,by omega,
      hP.mixed_bound hN ht i hj' (pow_le_pow_right₀ hw.le hj),
      fun hs hq => (hw.not_ge (t_le_one hP hN ht hl hs hq)).elim⟩

end Window

/-- Arbitrary (possibly repeated) orders give a window about their sum. -/
theorem mixed_coefficient_window (v : Valuation K Γ) (hv : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1)
    {P : K[X]} {d m : ℕ} (hd : P.natDegree ≤ d) (hm : 0 < m) (i : Fin m → ℕ)
    (hi : ∀ j, P.coeff (i j) ≠ 0) :
    ∃ h : ℕ, h ≤ m*d ∧ (∑ j, i j) ≤ h+d ∧ h ≤ (∑ j, i j)+d ∧
      (∏ j, v (P.coeff (i j))) ≤ v ((P^m).coeff h) := by
  obtain ⟨h,hmd,hl,hr,hv',_⟩ := Window.mixed_window v hv hd hm i hi
  exact ⟨h,hmd,hl,hr,hv'⟩

theorem mixed_coefficient_window_residue (v : Valuation K Γ)
    [CharZero (IsLocalRing.ResidueField v.valuationSubring)]
    {P : K[X]} {d m : ℕ} (hd : P.natDegree ≤ d) (hm : 0 < m) (i : Fin m → ℕ)
    (hi : ∀ j, P.coeff (i j) ≠ 0) :
    ∃ h : ℕ, h ≤ m*d ∧ (∑ j, i j) ≤ h+d ∧ h ≤ (∑ j, i j)+d ∧
      (∏ j, v (P.coeff (i j))) ≤ v ((P^m).coeff h) ∧
      ((∀ j ≤ (∑ j, i j)/m, v (P.coeff j) < 1) → (∃ q, 1 ≤ v (P.coeff q)) →
        (∑ j, i j) ≤ h) :=
  Window.mixed_window v (window_nat_unit v) hd hm i hi

end SpechtRankExponents
