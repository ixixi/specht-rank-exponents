module
public import SpechtRankExponents.BlockPin
public import Mathlib.Algebra.BigOperators.Fin

/-! Repetition and extraction in the two local coordinates. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation SpechtRankSeparation.Split Finset Polynomial
open scoped Classical

namespace SpechtRankExponents.Block

variable {N t m n d r s h j : ℕ}

/-- Repeat a block of even degree, leaving one residual block of arbitrary parity. -/
theorem repeated (hN : N = m*n+r) (ht : t = m*(2*d)+s) :
    ∃ B : (Fin m → Harmonic n (2*d)) → Harmonic r s → Harmonic N t,
      ∀ U V x y z u v w,
        binary U V (B x u) (B y v) (B z w) =
          (∏ a, binary U V (x a) (y a) (z a)) * binary U V u v w := by
  induction m generalizing N t with
  | zero =>
    simp only [zero_mul,zero_add] at hN ht
    subst N t
    exact ⟨fun _ u => u,by intros; simp⟩
  | succ m ih =>
    obtain ⟨B,hB⟩ := ih (N := m*n+r) (t := m*(2*d)+s) rfl rfl
    have hN' : N = n+(m*n+r) := by rw [hN,Nat.succ_mul]; omega
    let e := (finCongr hN').trans finSumFinEquiv.symm
    have ht' : t = 2*d+(m*(2*d)+s) := by rw [ht,Nat.succ_mul]; omega
    refine ⟨fun x u => join e ht' (x 0) (B (Fin.tail x) u),?_⟩
    intro U V x y z u v w
    rw [binary_join, hB, Fin.prod_univ_succ,
      show t/2-(2*d/2+(m*(2*d)+s)/2) = 0 by omega, pow_zero, one_mul, mul_assoc]
    rfl

theorem local_degree (p : P1) (x y z : Harmonic N t) :
    (binary (localU p) (localV p) x y z).natDegree ≤ t/2 := by
  unfold binary
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine (natDegree_C_mul_le _ _).trans ?_
  cases p with
  | some a =>
    simp only [localU,localV,one_pow,one_mul]
    rw [natDegree_pow,natDegree_X_add_C,mul_one]
    simpa using hi
  | none => simp [localU,localV]

theorem local_series (p : P1) (x y z : Harmonic n (2*d)) :
    binary (localU p) (localV p) x y z =
      ∑ i : Fin (d+1), C (T n (2*d) (2*d/2) (jet (2*d/2) p i) x y z) * X^i.val := by
  have h := local_degree p x y z
  have h' : (binary (localU p) (localV p) x y z).natDegree < d+1 := by omega
  refine ((binary (localU p) (localV p) x y z).as_sum_range_C_mul_X_pow' h').trans ?_
  simp_rw [binary_coeff]
  exact (Fin.sum_univ_eq_sum_range
    (fun i => C (T n (2*d) (2*d/2) (jet (2*d/2) p i) x y z) * X^i) _).symm

theorem repeated_coeff (p : P1) (x y z : Fin m → Harmonic n (2*d)) (h : ℕ) :
    (∏ a, binary (localU p) (localV p) (x a) (y a) (z a)).coeff h =
      ∑ b : Fin m → Fin (d+1), (if ∑ a, (b a).val = h then (1:ℂ) else 0) *
        ∏ a, T n (2*d) (2*d/2) (jet (2*d/2) p (b a)) (x a) (y a) (z a) := by
  simp_rw [local_series]
  rw [Fintype.prod_sum, finsetSum_coeff]
  apply sum_congr rfl
  intro b _
  rw [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, coeff_C_mul, coeff_X_pow]
  simp [eq_comm (a := h)]

theorem extract (hN : N = m*n+r) (ht : t = m*(2*d)+s) (hr : 3*s ≤ r)
    (p : P1) (hj : j ≤ s/2) (h : ℕ) :
    ∃ L M R : Fin (s/2+1) → (Fin m → Harmonic n (2*d)) → Harmonic N t,
      ∀ x y z,
        (∏ a, binary (localU p) (localV p) (x a) (y a) (z a)).coeff h =
          ∑ i, T N t (t/2) (jet (t/2) p (h+j)) (L i x) (M i y) (R i z) := by
  obtain ⟨B,hB⟩ := repeated hN ht
  obtain ⟨u,v,w,hu⟩ := local_pins hr p (X^j) (by simpa using hj)
  refine ⟨fun i x => B x (u i),fun i y => B y (v i),fun i z => B z (w i),?_⟩
  intro x y z
  simp_rw [← binary_coeff, hB]
  rw [← finsetSum_coeff, ← mul_sum, hu, coeff_mul_X_pow]

end SpechtRankExponents.Block
