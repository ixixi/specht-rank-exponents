module

public import InvariantTensorRank.Grid

@[expose] public section
noncomputable section
namespace InvariantTensorRank

open Tensor

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
variable {I : ι → Type*} [∀ i, Fintype (I i)]

omit [CharZero K] in
theorem append_remainder {m r h : ℕ} {u C : ℝ} (hu : 1 < u) (hC : 1 ≤ C) (hr : r ≤ h)
    (hbound : ∀ X : (∀ i, Fin (m*h) → I i) → K, Invariant X →
      (rank X : ℝ) ≤ C * ((u ^ h) ^ 5) ^ m * asymptoticRank X)
    {Y : (∀ i, Fin (m*h+r) → I i) → K} (hY : Invariant Y) :
    (rank Y : ℝ) ≤ (((Fintype.card (∀ i, I i) : ℝ) + 1) ^ h * C) *
      (u ^ 5) ^ (m*h+r) * asymptoticRank Y := by
  have hnonneg := asymptotic_nonneg Y
  have hs (w : ∀ i, Fin r → I i) :
      (rank (slice Y w) : ℝ) ≤ C * ((u ^ h) ^ 5) ^ m * asymptoticRank Y :=
    (hbound _ (invariant_slice hY w)).trans
      (mul_le_mul_of_nonneg_left (asymptotic_slice Y w) (by positivity))
  refine (rank_remainder Y _ hs).trans ?_
  let D := (Fintype.card (∀ i, I i) : ℝ)
  have hD : D ^ r ≤ (D+1) ^ h := calc
    _ ≤ (D+1) ^ r := pow_le_pow_left₀ (by unfold D; positivity)
      (le_add_of_nonneg_right zero_le_one) _
    _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_left (by unfold D; positivity)) hr
  have hp : ((u ^ h) ^ 5) ^ m ≤ (u ^ 5) ^ (m*h+r) := by
    rw [← pow_mul u h 5, Nat.mul_comm h, pow_mul u 5 h, ← pow_mul (u^5) h m, Nat.mul_comm h]
    exact pow_le_pow_right₀ (one_le_pow₀ hu.le) (by omega)
  calc
    _ ≤ (D+1) ^ h * (C * (u ^ 5) ^ (m*h+r) * asymptoticRank Y) := by
      refine mul_le_mul hD ?_ (by positivity) (by unfold D; positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hnonneg
    _ = _ := by unfold D; ring

theorem fixed_growth (K : Type*) [Field K] [CharZero K] (I : ι → Type*) [∀ i, Fintype (I i)]
    {u : ℝ} (hu : 1 < u) :
    ∃ (h : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ N : ℕ, h ≤ N →
      ∀ X : (∀ i, Fin N → I i) → K, Invariant X →
        (rank X : ℝ) ≤ C * (u ^ 5) ^ N * asymptoticRank X := by
  classical
  obtain ⟨h,hh,hd⟩ := Block.choose_block (∀ i, I i) hu
  let D := (Fintype.card (∀ i, I i) : ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  have hδ := one_lt_pow₀ hu hh.ne'
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (D ^ h) hδ
  have ht' := ht.le.trans (pow_le_pow_right₀ hδ.le (Nat.le_succ t))
  obtain ⟨C,hC,hb⟩ := Block.grid_estimate K hδ (Nat.succ_pos _) ht' hd
  refine ⟨h,(D+1)^h*C,one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_add_of_nonneg_left hD)) hC, fun N hN => ?_⟩
  let m := N/h
  let r := N%h
  have hm : 0 < m := Nat.div_pos hN hh
  have hr : r ≤ h := (Nat.mod_lt N hh).le
  have he : N = m*h+r := by rw [Nat.mul_comm m]; exact (Nat.div_add_mod _ _).symm
  rw [he]
  exact fun X hX => append_remainder hu hC hr (hb m hm) hX

/-- Uniform in the degree and the tensor after fixing the characteristic-zero field. -/
theorem point (K : Type*) [Field K] [CharZero K] (I : ι → Type*) [∀ i, Fintype (I i)]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ X : (∀ i, Fin N → I i) → K, Invariant X →
      (rank X : ℝ) ≤ (2 : ℝ) ^ (ε * N) * asymptoticRank X := by
  let u := (2 : ℝ) ^ (ε / 6)
  have hu : 1 < u := Real.one_lt_rpow (by norm_num) (by positivity)
  obtain ⟨h,C,_,hb⟩ := fixed_growth K I hu
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C hu
  refine ⟨max k h, fun N hN X hX => ?_⟩
  obtain ⟨hkN,hhN⟩ := max_le_iff.mp hN
  refine (hb N hhN X hX).trans (mul_le_mul_of_nonneg_right ?_ (asymptotic_nonneg X))
  calc
    _ ≤ u ^ N * (u ^ 5) ^ N := mul_le_mul_of_nonneg_right
      (hk.le.trans (pow_le_pow_right₀ hu.le hkN)) (by positivity)
    _ = (u ^ 6) ^ N := by rw [← mul_pow, pow_succ' u 5]
    _ = (2 : ℝ) ^ (ε * N) := by
      unfold u
      rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
      congr 1
      push_cast
      ring

end InvariantTensorRank
