module

public import SpechtRankExponents.NetFamily

/-! Round prices to a finite geometric grid. All sizes and all arrays use
the same neighborhood, including sizes with an incomplete final block. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation InvariantTensorRank InvariantTensorRank.Tensor
open InvariantTensorRank.Word InvariantTensorRank.Block Filter Topology
namespace SpechtRankExponents.Net

variable {Ω : Type*} [TopologicalSpace Ω] {Φ : Ω → Point}
  {I : Type} [Fintype I] [DecidableEq I] {m n h t : ℕ} {δ z : ℝ}

theorem level (hc : Pointwise Φ) (x : Ω) (hδ : 1 < δ) (hz : 1 ≤ z)
    (ht : z ≤ δ ^ t) (ht' : 0 < t)
    (hV : (Fintype.card (Fin 3 → I) : ℝ)^h ≤ δ ^ t)
    (hd : (Fintype.card (Alphabet I h) : ℝ) ≤ δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ m : ℕ, 0 < m →
      ∀ p : (Fin m → Alphabet I h) → ℂ, Symmetric p → p ≠ 0 →
        value (Φ x) (lift p) ≤ z ^ m → value (Φ y) (lift p) ≤ C * (z * δ ^ 4) ^ m := by
  let B := {b : (Σ m : ℕ, (Fin m → Alphabet I h) → ℂ) //
    0 < b.1 ∧ Symmetric b.2 ∧ b.2 ≠ 0 ∧ value (Φ x) (lift b.2) ≤ z ^ b.1}
  by_cases hex : Nonempty B
  · obtain ⟨C,hC,hb⟩ := family hc (B := B) (fun i => i.val.1) (fun i => i.val.2)
      (fun i => i.property.1) (fun i => i.property.2.1) (fun i => i.property.2.2.1)
      (fun i => i.property.2.2.2) hδ hz ht ht' hV hd
    refine ⟨C,hC,?_⟩
    filter_upwards [hb] with y hy
    exact fun m hm p hp hn ha => hy ⟨⟨m,p⟩,hm,hp,hn,ha⟩
  exact ⟨1,le_rfl,Eventually.of_forall fun _ m hm p hp hn ha =>
    (hex ⟨⟨⟨m,p⟩,hm,hp,hn,ha⟩⟩).elim⟩

theorem grid (hc : Pointwise Φ) (x : Ω) (hδ : 1 < δ) (ht : 0 < t)
    (hV : (Fintype.card (Fin 3 → I) : ℝ)^h ≤ δ ^ t)
    (hd : (Fintype.card (Alphabet I h) : ℝ) ≤ δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ m : ℕ, 0 < m →
      ∀ X : Array (Fin (m*h) → I), Invariant X →
      value (Φ y) X ≤ C * (δ ^ 5) ^ m * value (Φ x) X := by
  choose C hC hb using fun j : Fin (t+1) => level hc x hδ (one_le_pow₀ hδ.le (n := j.val))
    (pow_le_pow_right₀ hδ.le (Nat.le_of_lt_succ j.isLt)) ht hV hd
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
  refine ⟨C j,hC j,?_⟩
  filter_upwards [eventually_all.mpr hb] with y hy
  intro m hm X hX
  have hCj := hC j
  by_cases hne : X = 0
  · simp [hne,value,Point.zero]
  have htop : value (Φ x) X ≤ (δ ^ t)^m := calc
    _ ≤ (rank X : ℝ) := value_le_rank _ _
    _ ≤ (Fintype.card (Fin 3 → Fin (m*h) → I) : ℝ) := Nat.cast_le.mpr (rank_le_card X)
    _ = ((Fintype.card (Fin 3 → I) : ℝ)^h)^m := by
      rw [card_words (legs I), Nat.cast_pow, Nat.mul_comm, pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hV _
  obtain ⟨l,hl,hδl⟩ := grid_point hδ (one_le_value _ hne) htop
  have hp : coords X ≠ 0 := by
    intro he
    apply hne
    rw [← Tensor.rank_zero_iff, ← rank_lift_coords hX, he]
    exact (Tensor.rank_zero_iff _).mpr rfl
  have hq := hy l m hm (coords X) (symmetric_coords hX) hp
    ((value_lift_coords (Φ x) hX).le.trans hl)
  rw [value_lift_coords _ hX, mul_pow] at hq
  have hv := value_nonneg (Φ x) X
  calc
    _ ≤ C l * ((δ ^ (l : ℕ)) ^ m * (δ ^ 4) ^ m) := hq
    _ ≤ C j * (value (Φ x) X * δ ^ m * (δ ^ 4) ^ m) := by
      have hCl := hC l
      exact mul_le_mul (hj l (Finset.mem_univ _))
        (mul_le_mul_of_nonneg_right hδl (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [show (5 : ℕ) = 4+1 from rfl, pow_succ, mul_pow]; ring

omit [DecidableEq I] in
theorem append (φ ψ : Point) {r : ℕ} {u C : ℝ} (hu : 1 < u) (hC : 1 ≤ C) (hr : r ≤ h)
    (hbound : ∀ X : Array (Fin (m*h) → I), Invariant X →
      value ψ X ≤ C * ((u ^ h) ^ 5) ^ m * value φ X)
    {Y : Array (Fin (m*h+r) → I)} (hY : Invariant Y) :
    value ψ Y ≤ (((Fintype.card (Fin 3 → I) : ℝ) + 1) ^ h * C) *
      (u ^ 5) ^ (m*h+r) * value φ Y := by
  have hnonneg := value_nonneg φ Y
  have hs (w : Fin 3 → Fin r → I) :
      value ψ (slice Y w) ≤ C * ((u ^ h) ^ 5) ^ m * value φ Y :=
    (hbound _ (invariant_slice hY w)).trans
      (mul_le_mul_of_nonneg_left (value_slice φ Y w) (by positivity))
  refine (value_remainder ψ Y _ hs).trans ?_
  let D := (Fintype.card (Fin 3 → I) : ℝ)
  have hD : D ^ r ≤ (D+1) ^ h := calc
    _ ≤ (D+1) ^ r := pow_le_pow_left₀ (by unfold D; positivity)
      (le_add_of_nonneg_right zero_le_one) _
    _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_left (by unfold D; positivity)) hr
  have hp : ((u ^ h) ^ 5) ^ m ≤ (u ^ 5) ^ (m*h+r) := by
    rw [← pow_mul u h 5, Nat.mul_comm h, pow_mul u 5 h, ← pow_mul (u^5) h m, Nat.mul_comm h]
    exact pow_le_pow_right₀ (one_le_pow₀ hu.le) (by omega)
  calc
    _ ≤ (D+1) ^ h * (C * (u ^ 5) ^ (m*h+r) * value φ Y) := by
      exact mul_le_mul hD
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hnonneg)
        (by positivity) (by unfold D; positivity)
    _ = _ := by unfold D; ring

theorem local_growth (hc : Pointwise Φ) (x : Ω) (I : Type) [Fintype I]
    {u : ℝ} (hu : 1 < u) :
    ∃ (h : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ N : ℕ, h ≤ N →
      ∀ X : Array (Fin N → I), Invariant X →
        value (Φ y) X ≤ C * (u ^ 5) ^ N * value (Φ x) X := by
  classical
  obtain ⟨h,hh,hd⟩ := choose_block (Fin 3 → I) hu
  let D := (Fintype.card (Fin 3 → I) : ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  have hδ := one_lt_pow₀ hu hh.ne'
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt (D ^ h) hδ
  have ht' := ht.le.trans (pow_le_pow_right₀ hδ.le (Nat.le_succ t))
  obtain ⟨C,hC,hb⟩ := grid hc x hδ (Nat.succ_pos _) ht' hd
  refine ⟨h,(D+1)^h*C,one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_add_of_nonneg_left hD)) hC,?_⟩
  filter_upwards [hb] with y hy
  intro N hN
  let m := N/h
  let r := N%h
  have hm : 0 < m := Nat.div_pos hN hh
  have hr : r ≤ h := (Nat.mod_lt N hh).le
  have he : N = m*h+r := by rw [Nat.mul_comm m]; exact (Nat.div_add_mod _ _).symm
  rw [he]
  exact fun X hX => append _ _ hu hC hr (hy m hm) hX

end SpechtRankExponents.Net
