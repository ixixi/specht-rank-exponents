module

public import SpechtRankExponents.WindowPeak
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-! Consecutive maximizers of the weight on a power are at distance at
most the degree. The Euler relation detects a hypothetical isolated term. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents.Window

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {N : ℕ} {t : Γ}

theorem euler_coeff (P : K[X]) (j : ℕ) :
    (X * derivative P).coeff j = P.coeff j * j := by
  cases j with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

theorem euler_power (P : K[X]) (m : ℕ) :
    P * (X * derivative (P ^ m)) = (C (m : K) * (X * derivative P)) * P ^ m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [derivative_pow, Nat.succ_sub_one, pow_succ]
    ring

theorem euler_sum (P : K[X]) (m n : ℕ) :
    (∑ a ∈ antidiagonal n, P.coeff a.1 * (P ^ m).coeff a.2 *
      ((a.2 : K) - ↑(m*a.1))) = 0 := by
  have he := congrArg (fun F : K[X] => F.coeff n) (euler_power P m)
  change (P * (X * derivative (P ^ m))).coeff n =
    ((C (m : K) * (X * derivative P)) * P ^ m).coeff n at he
  rw [coeff_mul, coeff_mul] at he
  rw [← sub_eq_zero] at he
  rw [← he, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [coeff_C_mul, euler_coeff, euler_coeff, Nat.cast_mul]
  ring

theorem nat_sub_val_le (hv : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1) (i j : ℕ) :
    v ((i : K) - j) ≤ 1 := by
  have h (n : ℕ) : v (n : K) ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn]
    · exact (hv n hn).le
  exact (v.map_sub _ _).trans (max_le (h i) (h j))

variable {P : K[X]} {A : Γ} {l r m : ℕ}

/-- A maximizer to the right of the first one has a nearby predecessor.
Here residue characteristic zero keeps the Euler multiplier a unit. -/
theorem Face.previous (hP : Face v N t P A l r) (hN : N ≠ 0) (ht : 0 < t)
    (hv : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1)
    {h : ℕ} (hl : m*l < h) (hh : weight v N t (P^m) h = A^m) :
    ∃ j < h, h ≤ j+P.natDegree ∧ weight v N t (P^m) j = A^m := by
  let U := P^m
  let F := fun a : ℕ × ℕ => P.coeff a.1 * U.coeff a.2 * ((a.2 : K) - ↑(m*a.1))
  have hm := hP.pow hN ht m
  have he : v (F (l,h)) = v (P.coeff l * U.coeff h) := by
    change v (_ * ((h : K) - ↑(m*l))) = _
    rw [map_mul, ← Nat.cast_sub hl.le, hv _ (by omega), mul_one]
  have hwt : v (F (l,h)) ^ N * t ^ (l+h) = A * A^m := by
    rw [he, weight_mul v N t P U rfl, hP.left]
    exact congrArg (A * ·) hh
  by_contra! hgap
  have hval : v (∑ a ∈ antidiagonal (l+h), F a) = v (F (l,h)) := by
    apply v.map_sum_eq_of_lt (by simp)
    rintro ⟨a,b⟩ hab
    obtain ⟨hs,hne⟩ := mem_sdiff.mp hab
    have hsum : a+b=l+h := mem_antidiagonal.mp hs
    have hle : v (F (a,b)) ≤ v (P.coeff a * U.coeff b) := by
      change v (_ * ((b : K) - ↑(m*a))) ≤ _
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_left (nat_sub_val_le hv b (m*a)) zero_le).trans_eq (mul_one _)
    refine hle.trans_lt ?_
    rw [← scale_lt hN ht (l+h), hwt, weight_mul v N t P U hsum]
    by_contra! hge
    obtain ⟨ha,hb⟩ := hP.eq_both hm hge
    have hla := (hP.inside a ha).1
    have hna : a ≠ l := by
      intro heq
      exact hne (mem_singleton.mpr (Prod.ext heq (show b = h by omega)))
    have had := le_natDegree_of_ne_zero (p := P) (n := a) (by
      intro hz
      rw [weight, hz, map_zero, zero_pow hN, zero_mul] at ha
      exact hP.pos.ne ha)
    exact hgap b (by omega) (by omega) hb
  have hz : (∑ a ∈ antidiagonal (l+h), F a) = 0 := euler_sum P m _
  rw [hz, map_zero] at hval
  rw [← hval, zero_pow hN, zero_mul] at hwt
  exact (mul_pos hP.pos hm.pos).ne hwt

/-- A pair of maximizing indices bracketing the target, possibly equal. -/
theorem Face.bracket (hP : Face v N t P A l r) (hN : N ≠ 0) (ht : 0 < t)
    (hv : ∀ n : ℕ, n ≠ 0 → v (n : K) = 1)
    {i : ℕ} (hli : l ≤ i) (hir : i ≤ r) (m : ℕ) :
    ∃ j h, j ≤ m*i ∧ m*i ≤ h ∧ h ≤ j+P.natDegree ∧
      weight v N t (P^m) j = A^m ∧ weight v N t (P^m) h = A^m := by
  have hx : ∃ n, m*i ≤ n ∧ weight v N t (P^m) n = A^m :=
    ⟨m*r,Nat.mul_le_mul_left m hir, (hP.pow hN ht m).right⟩
  obtain ⟨h₁,h₂⟩ := Nat.find_spec hx
  rcases h₁.eq_or_lt with he | hlt
  · exact ⟨_,_,he.ge,he.le,Nat.le_add_right _ _,h₂,h₂⟩
  obtain ⟨j,hj,hgap,hj'⟩ := hP.previous hN ht hv
    ((Nat.mul_le_mul_left _ hli).trans_lt hlt) h₂
  have hj₁ : j ≤ m*i := by
    by_contra! hgt
    exact Nat.find_min hx hj ⟨hgt.le,hj'⟩
  exact ⟨j,_,hj₁,h₁,hgap,hj',h₂⟩

end SpechtRankExponents.Window
