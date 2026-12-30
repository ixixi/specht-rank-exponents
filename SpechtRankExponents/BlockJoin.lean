module

public import SpechtRankExponents.SpechtJets

/-! The product rule for binary forms on disjoint harmonic blocks. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation SpechtRankSeparation.Split Finset Polynomial
open scoped Classical

namespace SpechtRankExponents.Block

variable {N m n t r s : ℕ}

def binary (U V : ℂ[X]) (x y z : Harmonic N t) : ℂ[X] :=
  ∑ j ∈ range (t/2+1), C (F N t j x y z) * (U^(t/2-j) * V^j)

theorem index_le (x y z : Harmonic N t) (q : Quad N) (hq : term x y z q ≠ 0) :
    index q ≤ t/2 := by
  rcases q with ⟨Z,A,B,C⟩
  unfold term at hq
  split at hq
  · rename_i hg
    have := (value_degree x y z Z A B C hg hq).1
    change A.card ≤ _
    omega
  · exact False.elim (hq rfl)

theorem binary_quads (U V : ℂ[X]) (x y z : Harmonic N t) :
    binary U V x y z =
      ∑ q : Quad N, C (term x y z q) * (U^(t/2-index q) * V^index q) := by
  unfold binary
  simp_rw [F_as_sum, map_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  by_cases hq : term x y z q = 0
  · simp [hq]
  rw [sum_eq_single_of_mem (index q) (mem_range.mpr (Nat.lt_succ_of_le (index_le x y z q hq)))]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]

/-- A pair of odd blocks produces exactly one extra factor of U. -/
theorem binary_join (e : Fin N ≃ Fin m ⊕ Fin n) (ht : t = r+s)
    (U V : ℂ[X]) (x y z : Harmonic m r) (u v w : Harmonic n s) :
    binary U V (join e ht x u) (join e ht y v) (join e ht z w) =
      U^(t/2-(r/2+s/2)) * (binary U V x y z * binary U V u v w) := by
  rw [binary_quads, binary_quads, binary_quads, sum_mul_sum, ← Fintype.sum_prod_type',
    mul_sum]
  apply Fintype.sum_equiv (splitQuad e)
  intro q
  rw [join_term]
  have he : index (splitQuad e q).1 + index (splitQuad e q).2 = index q :=
    split_card e q.2.1
  by_cases hl : term x y z (splitQuad e q).1 = 0
  · simp [hl]
  by_cases hr : term u v w (splitQuad e q).2 = 0
  · simp [hr]
  have ha := index_le x y z _ hl
  have hb := index_le u v w _ hr
  have h : t/2-index q =
      (t/2-(r/2+s/2)) + (r/2-index (splitQuad e q).1) + (s/2-index (splitQuad e q).2) := by
    omega
  rw [h, ← he, pow_add, pow_add, pow_add, map_mul]
  ring

theorem parity_correction (r s : ℕ) :
    (r+s)/2-(r/2+s/2) = if r%2=1 ∧ s%2=1 then 1 else 0 := by
  split <;> omega

def localU : P1 → ℂ[X]
  | some _ => 1
  | none => X

def localV : P1 → ℂ[X]
  | some z => X + C z
  | none => 1

theorem binary_coeff (x y z : Harmonic N t) (p : P1) (i : ℕ) :
    (binary (localU p) (localV p) x y z).coeff i = T N t (t/2) (jet (t/2) p i) x y z := by
  unfold binary T
  rw [finsetSum_coeff]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ t/2 := by simpa using hj
  rw [coeff_C_mul, mul_comm]
  cases p with
  | some z => simp [localU,localV,jet]
  | none =>
    simp [localU,localV,jet,coeff_X_pow,show i=t/2-j ↔ i+j=t/2 by omega]

end SpechtRankExponents.Block
