module
public import SpechtRankExponents.BoundaryW

/-! Homogeneous coordinates and the coefficients of the restriction map
used at the exceptional point. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Finset Polynomial
open SpechtRankSeparation.BoundaryWork SpechtRankSeparation.Split
open scoped Classical

namespace SpechtRankExponents.Block

variable {N t a l j : ℕ}

/-- In the coordinates [-4:1], division by (-4)^D gives the standard chart. -/
theorem W_homogeneous (h : 3*t ≤ N) (x y z : Harmonic N t) :
    Q N t t t x y z = 2^t * ((-4:ℂ)^(t/2))⁻¹ * (binary (C (-4)) 1 x y z).eval 0 := by
  rw [W_jet h,mul_assoc]
  congr 1
  simp only [harmonicJet,T,jet_finite_eq,Nat.choose_zero_right,Nat.cast_one,one_mul,
    Nat.sub_zero,binary,eval_finsetSum,eval_mul,eval_C,eval_pow,one_pow,mul_one,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have hp : (-4:ℂ)^(t/2) * (-1/4)^i = (-4)^(t/2-i) := by
    calc
      _ = (-4:ℂ)^(t/2-i) * ((-4)*(-1/4))^i := by
        rw [mul_pow,← mul_assoc,← pow_add,show t/2-i+i=t/2 by omega]
      _ = _ := by norm_num
  have hu := pow_ne_zero (t/2) (by norm_num : (-4:ℂ) ≠ 0)
  apply mul_left_cancel₀ hu
  rw [mul_inv_cancel_left₀ hu, ← mul_assoc, hp, mul_comm]

theorem W_lift_start (a l : ℕ) : liftCoeff (3*a) (a-l) l l 0 = 1 := liftCoeff_zero l

theorem W_lift_ne (hl : l ≤ a) (hj : j ≤ l) :
    liftCoeff (3*a) (a-l) l l j ≠ 0 := by
  rw [liftCoeff,Active.coeff_eq hj]
  have hd : (l.descFactorial j : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hj).ne'
  exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne') hd)) (fall_ne l hj (by omega))

theorem W_lift_denom (hj : j < l) : ((j:ℂ)+1)*(l-j) ≠ 0 := by
  have hj' : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  exact mul_ne_zero hj' (sub_ne_zero.mpr (by exact_mod_cast hj.ne'))

theorem W_lift_step (hl : l ≤ a) (hj : j < l) :
    liftCoeff (3*a) (a-l) l l (j+1) =
      -liftCoeff (3*a) (a-l) l l j *
        (((l:ℂ)-j) * ((↑(3*a-2*(a-l)):ℂ)-l+j+1)) / (((j:ℂ)+1)*(l-j)) := by
  have he := liftCoeff_step (n := 3*a) (u := a-l) l hj (by omega) le_rfl
  rw [(div_eq_iff (W_lift_ne hl hj.le)).mp he]
  ring

theorem W_lift_formula (hl : l ≤ a) (x : Harmonic (3*a) (a-l)) (y : Harmonic (3*l) l)
    (S : Finset (Fin (3*(a+l)))) :
    (liftPair rfl hl le_rfl (x,y)).val S =
      ∑ j ∈ range (l+1), liftCoeff (3*a) (a-l) l l j *
        up^[l-j] x.val (split (bridge (m:=a) (l:=l) rfl) S).1 *
        up^[j] y.val (split (bridge (m:=a) (l:=l) rfl) S).2 :=
  lift_formula (bridge (m:=a) (l:=l) rfl) x (by omega) l
    (by omega : a-l+l=a) le_rfl y S

end SpechtRankExponents.Block
