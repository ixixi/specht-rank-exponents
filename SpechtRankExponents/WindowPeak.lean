module

public import SpechtRankExponents.WindowSlope

/-! Extreme coefficients of a weighted initial form survive taking powers. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents.Window

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {N : ℕ} {t : Γ}

theorem scale_le {a b : Γ} (hN : N ≠ 0) (ht : 0 < t) (n : ℕ) :
    a ^ N * t ^ n ≤ b ^ N * t ^ n ↔ a ≤ b := by
  rw [mul_le_mul_iff_left₀ (pow_pos ht _), pow_le_pow_iff_left₀ zero_le zero_le hN]

theorem scale_lt {a b : Γ} (hN : N ≠ 0) (ht : 0 < t) (n : ℕ) :
    a ^ N * t ^ n < b ^ N * t ^ n ↔ a < b := by
  rw [mul_lt_mul_iff_left₀ (pow_pos ht _), pow_lt_pow_iff_left₀ zero_le zero_le hN]

theorem weight_mul (v : Valuation K Γ) (N : ℕ) (t : Γ) (P Q : K[X]) {j k n : ℕ}
    (he : j+k=n) :
    v (P.coeff j * Q.coeff k) ^ N * t ^ n =
      weight v N t P j * weight v N t Q k := by
  rw [weight, weight, map_mul, mul_pow, ← he, pow_add, mul_mul_mul_comm]

/-- Support endpoints of a nonzero weighted initial form. -/
structure Face (v : Valuation K Γ) (N : ℕ) (t : Γ) (P : K[X]) (A : Γ) (l r : ℕ) : Prop where
  pos : 0 < A
  bound : ∀ j, weight v N t P j ≤ A
  inside : ∀ j, weight v N t P j = A → l ≤ j ∧ j ≤ r
  left : weight v N t P l = A
  right : weight v N t P r = A

variable {P Q : K[X]} {A B : Γ} {l r s u : ℕ}

theorem face_of_bound (hN : N ≠ 0) (hA : 0 < A) (hb : ∀ j, weight v N t P j ≤ A)
    {i : ℕ} (hL : ∃ j ≤ i, weight v N t P j = A)
    (hR : ∃ q > i, weight v N t P q = A) :
    ∃ l r, l ≤ i ∧ i < r ∧ Face v N t P A l r := by
  let S := P.support.filter (fun j => weight v N t P j = A)
  have hs (j : ℕ) : j ∈ S ↔ weight v N t P j = A := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_support_iff.mpr ?_,h⟩⟩
    intro hz
    rw [weight, hz, map_zero, zero_pow hN, zero_mul] at h
    exact hA.ne h
  obtain ⟨j,hj,hj'⟩ := hL
  obtain ⟨q,hq,hq'⟩ := hR
  have hn : S.Nonempty := ⟨j, (hs j).mpr hj'⟩
  obtain ⟨l,hl,hmin⟩ := exists_min_image S id hn
  obtain ⟨r,hr,hmax⟩ := exists_max_image S id hn
  exact ⟨l,r,le_trans (hmin _ ((hs j).mpr hj')) hj,
    lt_of_lt_of_le hq (hmax _ ((hs q).mpr hq')),
    hA,hb,fun k hk => ⟨hmin k ((hs k).mpr hk),hmax k ((hs k).mpr hk)⟩,
    (hs l).mp hl,(hs r).mp hr⟩

theorem Face.mul_bound (hP : Face v N t P A l r) (hQ : Face v N t Q B s u)
    (j k : ℕ) : weight v N t P j * weight v N t Q k ≤ A*B :=
  mul_le_mul_of_nonneg (hP.bound j) (hQ.bound k) zero_le zero_le

theorem Face.eq_both (hP : Face v N t P A l r) (hQ : Face v N t Q B s u)
    {j k : ℕ} (h : A*B ≤ weight v N t P j * weight v N t Q k) :
    weight v N t P j = A ∧ weight v N t Q k = B := by
  constructor
  · exact le_antisymm (hP.bound j) ((mul_le_mul_iff_left₀ hQ.pos).mp
      (h.trans (mul_le_mul_of_nonneg_left (hQ.bound k) zero_le)))
  · exact le_antisymm (hQ.bound k) ((mul_le_mul_iff_right₀ hP.pos).mp
      (h.trans (mul_le_mul_of_nonneg_right (hP.bound j) zero_le)))

theorem mul_witness (v : Valuation K Γ) (hN : N ≠ 0) (ht : 0 < t)
    (P Q : K[X]) (n : ℕ) :
    ∃ j k, j+k=n ∧ weight v N t (P*Q) n ≤ weight v N t P j * weight v N t Q k := by
  have hn : (antidiagonal n).Nonempty := ⟨(0,n), by simp⟩
  obtain ⟨⟨j,k⟩,hj,hmax⟩ := exists_max_image (antidiagonal n)
    (fun a => v (P.coeff a.1 * Q.coeff a.2)) hn
  have he : j+k=n := mem_antidiagonal.mp hj
  refine ⟨j,k,he,?_⟩
  rw [← weight_mul v N t P Q he, weight, (scale_le hN ht n), coeff_mul]
  exact v.map_sum_le hmax

theorem Face.mul_extreme (hP : Face v N t P A l r) (hQ : Face v N t Q B s u)
    (hN : N ≠ 0) (ht : 0 < t) {i j : ℕ} (hi : weight v N t P i = A)
    (hj : weight v N t Q j = B)
    (hs : ∀ a b, a+b=i+j → l ≤ a → a ≤ r → s ≤ b → b ≤ u → a=i ∧ b=j) :
    weight v N t (P*Q) (i+j) = A*B := by
  have he : v ((P*Q).coeff (i+j)) = v (P.coeff i * Q.coeff j) := by
    rw [coeff_mul]
    apply v.map_sum_eq_of_lt (j := (i,j)) (by simp)
    rintro ⟨a,b⟩ h
    obtain ⟨hab,hne⟩ := mem_sdiff.mp h
    have hsum : a+b=i+j := mem_antidiagonal.mp hab
    change v (P.coeff a * Q.coeff b) < v (P.coeff i * Q.coeff j)
    rw [← scale_lt hN ht (i+j), weight_mul v N t P Q hsum,
      weight_mul v N t P Q rfl, hi,hj]
    by_contra! h'
    obtain ⟨ha,hb⟩ := hP.eq_both hQ h'
    obtain ⟨ha₁,ha₂⟩ := hP.inside a ha
    obtain ⟨hb₁,hb₂⟩ := hQ.inside b hb
    obtain ⟨rfl,rfl⟩ := hs a b hsum ha₁ ha₂ hb₁ hb₂
    exact hne (mem_singleton_self _)
  rw [weight, he, weight_mul v N t P Q rfl, hi, hj]

theorem Face.mul (hP : Face v N t P A l r) (hQ : Face v N t Q B s u)
    (hN : N ≠ 0) (ht : 0 < t) :
    Face v N t (P*Q) (A*B) (l+s) (r+u) := by
  refine ⟨mul_pos hP.pos hQ.pos, ?_, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨j,k,_,h⟩ := mul_witness v hN ht P Q n
    exact h.trans (hP.mul_bound hQ j k)
  · intro n hn
    obtain ⟨j,k,hjk,h⟩ := mul_witness v hN ht P Q n
    obtain ⟨hj,hk⟩ := hP.eq_both hQ (hn ▸ h)
    have := hP.inside j hj
    have := hQ.inside k hk
    omega
  · exact hP.mul_extreme hQ hN ht hP.left hQ.left (by intros; omega)
  · exact hP.mul_extreme hQ hN ht hP.right hQ.right (by intros; omega)

theorem Face.pow (hP : Face v N t P A l r) (hN : N ≠ 0) (ht : 0 < t) (m : ℕ) :
    Face v N t (P^m) (A^m) (m*l) (m*r) := by
  induction m with
  | zero =>
    simp only [pow_zero, Nat.zero_mul]
    refine ⟨zero_lt_one, ?_, ?_, by simp [weight], by simp [weight]⟩
    · intro j
      cases j <;> simp [weight, coeff_one, zero_pow hN]
    · intro j
      cases j <;> simp [weight, coeff_one, zero_pow hN]
  | succ m ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact ih.mul hP hN ht

end SpechtRankExponents.Window
