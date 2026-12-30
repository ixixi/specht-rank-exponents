module

public import InvariantTensorRank.Forms

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Word

open MvPolynomial

variable {A K : Type*} {m n : ℕ} [Field K]

/-- Multidegree, keeping track of every variable before and after translation. -/
def jointIndex (p : MvPolynomial A K) (d : A →₀ ℕ) : Prop :=
  ∀ a b : A →₀ ℕ, ((taylor p).coeff a).coeff b ≠ 0 → a+b = d

theorem index_mul_X {p : MvPolynomial A K} {d : A →₀ ℕ} (h : jointIndex p d) (i : A) :
    jointIndex (p * X i) (d + Finsupp.single i 1) := by
  classical
  intro a b hab
  have ht : taylor (X i : MvPolynomial A K) = C (X i) + X i := by simp [taylor]
  rw [map_mul, ht, mul_add, mul_comm _ (C (X i)), AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_C_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_mul', coeff_mul_X'] at hab
  have dec (e : A →₀ ℕ) (he : i ∈ e.support) : e - Finsupp.single i 1 + Finsupp.single i 1 = e :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp he)))
  by_cases hb : (if i ∈ b.support then ((taylor p).coeff a).coeff
      (b - Finsupp.single i 1) else 0) = 0
  · rw [hb, zero_add] at hab
    split_ifs at hab with ha
    · rw [← h _ _ hab, add_right_comm, dec a ha]
    · simp at hab
  · split_ifs at hb with hb'
    · rw [← h _ _ hb, add_assoc, dec b hb']
    · simp at hb

theorem index_monomial (d : A →₀ ℕ) (r : K) : jointIndex (monomial d r) d := by
  classical
  induction d using Finsupp.induction₂ with
  | zero =>
    intro a b hab
    change ((taylor (C r)).coeff a).coeff b ≠ 0 at hab
    simp only [taylor, eval₂Hom_C, RingHom.comp_apply, coeff_C] at hab
    split_ifs at hab with ha
    · rw [coeff_C] at hab
      split_ifs at hab with hb
      · subst a; subst b; simp
      · contradiction
    · simp at hab
  | add_single i k d _ _ ih =>
    rw [monomial_add_single]
    clear * - ih
    induction k with
    | zero => simpa using ih
    | succ k h =>
      rw [pow_succ, ← mul_assoc, Finsupp.single_add, ← add_assoc]
      exact index_mul_X h i

variable [Fintype A]

def full (A K : Type*) [Field K] [Fintype A] (n : ℕ) : MvPolynomial A K :=
  form (fun _ : Fin n → A => (1 : K))

theorem full_pow (n : ℕ) : full A K n = (∑ i : A, (X i : MvPolynomial A K)) ^ n := by
  unfold full form
  have h : (∑ i : A, (X i : MvPolynomial A K)) ^ n =
      ∏ _j : Fin n, ∑ i : A, (X i : MvPolynomial A K) := by simp
  rw [h, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun w _ => monomial_sum_one _ _

theorem full_taylor (a : A →₀ ℕ) (ha : a.degree = n) (m : ℕ) :
    (taylor (full A K (m+n))).coeff a =
      ((↑((m+n).choose n) : K) * (full A K n).coeff a) • full A K m := by
  let U := ∑ i : A, (X i : MvPolynomial A K)
  let V := MvPolynomial.map (C : K →+* MvPolynomial A K) U
  have hu : U.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X _ i
  have hv : taylor U = V + C U := by
    simp [U, V, taylor, Finset.sum_add_distrib, add_comm]
  rw [full_pow, full_pow, full_pow]
  change (taylor (U ^ (m+n))).coeff a = (↑((m+n).choose n) * (U ^ n).coeff a) • U ^ m
  rw [map_pow, hv, add_pow, coeff_sum]
  have term (k : ℕ) :
      (V ^ k * C U ^ (m + n - k) * ((↑((m+n).choose k)) : MvPolynomial A (MvPolynomial A K))).coeff a =
      (↑((m+n).choose k) * (U ^ k).coeff a) • U ^ (m+n-k) := by
    rw [mul_comm _ (↑((m+n).choose k) : MvPolynomial A (MvPolynomial A K)), mul_comm (V ^ k),
      ← map_pow, ← map_natCast C, coeff_C_mul, coeff_C_mul, show V ^ k =
        MvPolynomial.map (C : K →+* MvPolynomial A K) (U ^ k) from (map_pow _ _ _).symm,
      coeff_map, smul_eq_C_mul, map_mul, map_natCast]
    ring
  rw [Finset.sum_eq_single n, term, Nat.add_sub_cancel]
  · intro k _ hk
    rw [term, (hu.pow k).coeff_eq_zero (by rw [ha, one_mul]; exact Ne.symm hk), mul_zero,
      zero_smul]
  · simp

theorem taylor_entry {p : (Fin m → A) → K} (hp : Symmetric p)
    (a b : A →₀ ℕ) (x : Fin m → A) (hx : counts x = a+b) :
    ((taylor (form p)).coeff a).coeff b =
      p x * ((taylor (full A K m)).coeff a).coeff b := by
  simp only [full, form, map_sum, coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases he : counts y = a+b
  · rw [symm_eq hp (he.trans hx.symm)]
    have hs : monomial (counts y) (p x) = C (p x) * monomial (counts y) (1 : K) := by
      rw [C_mul_monomial, mul_one]
    rw [hs, map_mul, show taylor (C (p x)) = C (C (p x)) by simp [taylor],
      coeff_C_mul, coeff_C_mul]
  · have zero (c : K) : ((taylor (monomial (counts y) c)).coeff a).coeff b = 0 := by
      by_contra hne
      exact he (index_monomial _ c a b hne).symm
    rw [zero, zero, mul_zero]

theorem value_entry {p : (Fin m → A) → K} (hp : Symmetric p)
    (x : Fin m → A) :
    (form p).coeff (counts x) = p x * (full A K m).coeff (counts x) := by
  classical
  unfold full
  rw [symm_coeff hp, symm_coeff (p := fun _ : Fin m → A => (1 : K)) (by intro σ w; rfl),
    mul_one, mul_comm]

omit [Field K] [Fintype A] in
theorem symmetric_tail {p : (Fin (m+n) → A) → K} (hp : Symmetric p) (w : Fin n → A) :
    Symmetric (fun v : Fin m → A => p (Fin.append v w)) := by
  intro σ v
  apply symm_eq hp
  rw [counts_append, counts_append]
  exact congrArg (· + counts w) (Equiv.sum_comp σ (fun i => Finsupp.single (v i) 1))

/-- For symmetric block coordinates, every Hasse coefficient is a scalar
multiple of the form of a single contraction. -/
theorem form_taylor {p : (Fin (m+n) → A) → K} (hp : Symmetric p) (w : Fin n → A) :
    (taylor (form p)).coeff (counts w) =
      ((↑((m+n).choose n) : K) * (full A K n).coeff (counts w)) •
        form (fun v : Fin m → A => p (Fin.append v w)) := by
  ext b
  by_cases hb : b.degree = m
  · obtain ⟨v,rfl⟩ := exists_counts b hb
    rw [taylor_entry hp _ _ (Fin.append v w) (by rw [counts_append, add_comm]),
      full_taylor _ (counts_degree w) m, coeff_smul, coeff_smul,
      value_entry (symmetric_tail hp w)]
    simp only [smul_eq_mul]
    ring
  · rw [(homogeneous_taylor (form_homogeneous p) _).coeff_eq_zero (by
        rw [counts_degree, Nat.add_sub_cancel]; exact hb), coeff_smul,
      (form_homogeneous _).coeff_eq_zero hb, smul_zero]

end Word
end InvariantTensorRank
