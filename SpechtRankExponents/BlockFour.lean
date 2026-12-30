module
public import SpechtRankExponents.BlockRepeat

/-! The four-point block used to reach the saturated face. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Finset Polynomial
open scoped Classical
namespace SpechtRankExponents.Block

def fourWeight (s : Finset (Fin 4)) : ℂ :=
  if s.card = 2 then if (0 ∈ s ∧ 3 ∈ s) ∨ (1 ∈ s ∧ 2 ∈ s) then -2 else 1 else 0

def four : Harmonic 4 2 :=
  ⟨fourWeight,by
    constructor
    · intro s hs
      simp [fourWeight,hs]
    · funext s
      by_cases h : s.card = 1
      · obtain ⟨i,rfl⟩ := card_eq_one.mp h
        have hu (a : Fin 4) : ({a} : Finset (Fin 4))ᶜ =
            ({0,1,2,3} : Finset (Fin 4)).erase a := by
          have he : (univ : Finset (Fin 4)) = {0,1,2,3} := by decide
          ext b
          rw [← he]
          simp
        rw [down,hu]
        fin_cases i <;> norm_num [fourWeight,Finset.sum_insert, Finset.insert_eq_of_mem]
      · apply sum_eq_zero
        intro i hi
        have hate : (insert i s).card ≠ 2 := by
          rw [card_insert_of_notMem (mem_compl.mp hi)]
          omega
        simp [fourWeight,hate]⟩

theorem four_zero : F 4 2 0 four four four = -12 := by
  simp only [F,Nat.mul_zero,Nat.sub_zero,powersetCard_zero,sum_singleton,union_empty]
  have hu : (univ : Finset (Fin 4)).powersetCard 2 =
      {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}} := by decide
  rw [hu]
  repeat rw [sum_insert (by decide)]
  norm_num [four,fourWeight,Finset.sum_insert]

theorem four_one : F 4 2 1 four four four = -48 := by
  simp only [F,show 2-2*1=0 by decide,powersetCard_zero,sum_singleton,compl_empty,
    powersetCard_one,sum_map,Function.Embedding.coeFn_mk,empty_union]
  have h (s : Finset (Fin 4)) : sᶜ = univ.filter (fun x => x ∉ s) := by ext; simp
  simp only [h,sum_filter]
  norm_num [four,fourWeight,Fin.sum_univ_four]

theorem four_binary (U V : ℂ[X]) :
    binary U V four four four = C (-12:ℂ) * (U + C (4:ℂ) * V) := by
  unfold binary
  rw [mul_add,← mul_assoc,← map_mul]
  norm_num [sum_range_succ,four_zero,four_one]

theorem face_factor (p : P1) (l : ℕ) :
    ∃ (j : ℕ) (f : ℂ[X]), j ≤ l ∧ (p ≠ some (-1/4) → j = 0) ∧ f.coeff 0 ≠ 0 ∧
      (binary (localU p) (localV p) four four four)^l = f * X^j := by
  by_cases h : p = some (-1/4)
  · refine ⟨l,C ((-48:ℂ)^l),le_rfl,fun hp => False.elim (hp h),?_,?_⟩
    · rw [coeff_C_zero]
      exact pow_ne_zero _ (by norm_num)
    · rw [h,four_binary,map_pow,← mul_pow]
      congr 1
      change C (-12:ℂ) * (1+C (4:ℂ)*(X+C (-1/4:ℂ))) = C (-48:ℂ) * X
      rw [mul_add (C (4:ℂ)),← map_mul, show (4:ℂ)*(-1/4) = -1 by norm_num,map_neg C (1:ℂ),map_one,
        ← add_assoc,add_right_comm,add_neg_cancel,zero_add,← mul_assoc,← map_mul]
      norm_num
  · refine ⟨0,_,Nat.zero_le _,fun _ => rfl,?_,by rw [pow_zero,mul_one]⟩
    rw [coeff_zero_eq_eval_zero,eval_pow,four_binary]
    apply pow_ne_zero
    cases p with
    | none => norm_num [localU,localV]
    | some z =>
      simp only [Option.some.injEq] at h
      rw [eval_mul,eval_C,eval_add,eval_mul,eval_C]
      apply mul_ne_zero (by norm_num)
      simp only [localU,localV,eval_one,eval_add,eval_X,eval_C,zero_add]
      intro he
      apply h
      linear_combination (1/4:ℂ)*he

end SpechtRankExponents.Block
