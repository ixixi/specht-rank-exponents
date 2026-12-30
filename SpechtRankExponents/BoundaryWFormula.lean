module
public import SpechtRankExponents.BlockPrices
public import SpechtRankSeparation.BoundaryRestore

/-! The signed coefficient formula for disjoint triples in every degree
of the stable range. Cancel the unused-site factor before evaluating at -1. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Finset Polynomial
open SpechtRankSeparation.BoundaryWork SpechtRankSeparation.Bernoulli
open SpechtRankSeparation.Split
open scoped Classical

namespace SpechtRankExponents.Block

variable {N t : ℕ}

theorem W_reduced (h : 3*t ≤ N) (x y z : Harmonic N t) :
    unionPoly x y z =
      ∑ q : Quad N, C (term x y z q) * ((1-X)^(t-2*index q) * X^(t+index q)) := by
  have hpoly := poly_eq h x y z
  change gen x y z = _ at hpoly
  rw [union_eq (by omega), show t+t+t=3*t by omega] at hpoly
  have hn : (1 + X : ℂ[X]) ≠ 0 := by
    intro he
    have := congrArg (Polynomial.eval (0 : ℂ)) he
    simp at this
  apply mul_left_cancel₀ (pow_ne_zero (N-3*t) hn)
  rw [hpoly,rhs,padded,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [kernel,Nat.add_zero]
  ring

/-- Disjoint triples in the harmonic basis, including the odd endpoint. -/
theorem W_formula (h : 3*t ≤ N) (x y z : Harmonic N t) :
    Q N t t t x y z =
      ∑ j ∈ range (t/2+1), (-1:ℂ)^j * 2^(t-2*j) * F N t j x y z := by
  have he : Q N t t t x y z = (-1:ℂ)^(3*t) * (unionPoly x y z).eval (-1) := by
    rw [union_eval,show t+t+t=3*t by omega,← mul_assoc,← pow_add,← two_mul,
      pow_mul,neg_one_sq,one_pow,one_mul]
  rw [he, W_reduced h]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_X,eval_pow,eval_sub,eval_one,
    show (1:ℂ)- -1 = 2 by norm_num,F_as_sum,mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s := range _)]
  apply sum_congr rfl
  rintro ⟨Z,A,B,D⟩ _
  by_cases ht : term x y z (Z,A,B,D) = 0
  · simp [ht]
  have hh := ht
  unfold term at hh
  split at hh
  · rename_i hg
    have hm := value_degree x y z Z A B D hg hh
    simp only [index]
    rw [sum_eq_single_of_mem A.card (mem_range.mpr (by omega))]
    · simp only [↓reduceIte]
      have hc := (W_coefficient (t:=t) (j:=A.card) (by omega)).1
      rw [Nat.add_assoc (3*t),pow_add _ (3*t)] at hc
      linear_combination term x y z (Z,A,B,D) * hc
    · intro i _ hn
      simp [hn.symm]
  · contradiction

theorem W_jet (h : 3*t ≤ N) (x y z : Harmonic N t) :
    Q N t t t x y z = 2^t * harmonicJet N t (some (-1/4)) 0 x y z := by
  rw [W_formula h,harmonicJet,T,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have hp : (2:ℂ)^t * (-1/4)^j = (-1)^j * 2^(t-2*j) := by
    calc
      _ = (2:ℂ)^(t-2*j) * (2^2 * (-1/4))^j := by
        rw [mul_pow,← pow_mul,← mul_assoc,← pow_add,show t-2*j+2*j=t by omega]
      _ = _ := by norm_num; ring
  simp only [jet_finite_eq,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,
    ← mul_assoc, hp]

end SpechtRankExponents.Block
