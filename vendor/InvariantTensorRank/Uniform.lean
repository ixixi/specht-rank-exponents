module

public import InvariantTensorRank.Generators

@[expose] public section
noncomputable section
namespace InvariantTensorRank

open Tensor
universe u
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem profile_choose (I : ι → Type*) [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] (N : ℕ) :
    profileCount I N =
      (N + Fintype.card (∀ i, I i) - 1).choose (Fintype.card (∀ i, I i) - 1) := by
  let D := Fintype.card (∀ i, I i)
  have hD : 0 < D := Fintype.card_pos
  change (D+N-1).choose N = (N+D-1).choose (D-1)
  rw [Nat.add_comm D N, ← Nat.choose_symm (show N ≤ N+D-1 by omega),
    show N+D-1-N = D-1 by omega]

theorem profile_small (I : ι → Type*) [∀ i, Fintype (I i)] {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ N : ℕ, k ≤ N → (profileCount I N : ℝ)^2 ≤ 2 ^ (ε*N) := by
  classical
  let D := Fintype.card (∀ i, I i)
  let v := (2 : ℝ) ^ ε
  have hv : 1 < v := Real.one_lt_rpow (by norm_num) hε
  have ev := (tendsto_pow_const_div_const_pow_of_one_lt (D*2) hv).eventually
    (gt_mem_nhds (show (0 : ℝ) < v⁻¹ by positivity))
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp ev
  refine ⟨k,fun N hN => ?_⟩
  have h := hk (N+1) (by omega)
  have ht := (div_lt_iff₀ (show 0 < v ^ (N+1) by positivity)).mp h
  rw [pow_succ, mul_comm _ v, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at ht
  have hcard : profileCount I N ≤ (N+1)^D := by
    unfold profileCount
    rw [← Word.profile_card]
    exact Block.profile_le _ _
  rw [Real.rpow_mul_natCast (by norm_num)]
  refine (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hcard) 2).trans ?_
  rw [Nat.cast_pow, ← pow_mul]
  exact ht.le

/-- One threshold is chosen before the characteristic-zero field, the
degree and the input. No ambient-field comparison of ordinary ranks
in the reverse direction is required. -/
theorem uniform (I : ι → Type*) [∀ i, Fintype (I i)] {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (K : Type u) [Field K] [CharZero K] (N : ℕ), N₀ ≤ N →
      ∀ X : (∀ i, Fin N → I i) → K, Invariant X →
        (rank X : ℝ) ≤ 2 ^ (ε * N) * asymptoticRank X := by
  obtain ⟨k,hk⟩ := generators.{u} I (show 0 < ε/2 by positivity)
  obtain ⟨l,hl⟩ := profile_small I (show 0 < ε/2 by positivity)
  refine ⟨max k l,fun K _ _ N hN X hX => ?_⟩
  have ha := asymptotic_nonneg X
  by_cases hne : X = 0
  · rw [(Tensor.rank_zero_iff _).mpr hne,Nat.cast_zero]
    exact mul_nonneg (by positivity) ha
  obtain ⟨hkN,hlN⟩ := max_le_iff.mp hN
  obtain ⟨S,hS,h1,hs⟩ := hk N hkN _ (one_le_asymptotic hne)
  refine (Nat.cast_le.mpr (rank_in_span K S h1 (hs K X hX le_rfl))).trans (hS.trans ?_)
  apply mul_le_mul_of_nonneg_right _ ha
  refine (mul_le_mul_of_nonneg_right (hl N hlN) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by norm_num)]
  congr 1
  ring

end InvariantTensorRank
