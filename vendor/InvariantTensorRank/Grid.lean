module

public import InvariantTensorRank.Threshold
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Block

open Word Tensor

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
variable {I : ι → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {m h t : ℕ} {δ z : ℝ}

theorem sublevel (K : Type*) [Field K] [CharZero K]
    (hδ : 1 < δ) (hz : 1 ≤ z) (ht : z ≤ δ ^ t) (ht' : 0 < t)
    (hV : (Fintype.card (∀ i, I i) : ℝ)^h ≤ δ ^ t)
    (hd : (Fintype.card (Sym (∀ i, I i) h) : ℝ) ≤ δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m → ∀ p : (Fin m → Sym (∀ i, I i) h) → K,
      Symmetric p → p ≠ 0 → asymptoticRank (lift p) ≤ z ^ m →
      (rank (lift p) : ℝ) ≤ C * (z * δ ^ 4) ^ m := by
  let B := {x : (Σ m : ℕ, (Fin m → Sym (∀ i, I i) h) → K) //
    0 < x.1 ∧ Symmetric x.2 ∧ x.2 ≠ 0 ∧ asymptoticRank (lift x.2) ≤ z ^ x.1}
  by_cases hex : Nonempty B
  · obtain ⟨C,hC,h⟩ := family_bound (B := B) (fun i => i.val.1) (fun i => i.val.2)
      (fun i => i.property.1) (fun i => i.property.2.1) (fun i => i.property.2.2.1)
      (fun i => i.property.2.2.2) hδ hz ht ht' hV hd
    exact ⟨C,hC,fun m hm p hp hn ha => h ⟨⟨m,p⟩,hm,hp,hn,ha⟩⟩
  · exact ⟨1,le_rfl,fun m hm p hp hn ha =>
      (hex ⟨⟨⟨m,p⟩,hm,hp,hn,ha⟩⟩).elim⟩

theorem grid_point (hδ : 1 < δ) {x : ℝ} (hx : 1 ≤ x) (ht : x ≤ (δ ^ t) ^ m) :
    ∃ j : Fin (t+1), x ≤ (δ ^ (j:ℕ)) ^ m ∧ (δ ^ (j:ℕ)) ^ m ≤ x * δ ^ m := by
  classical
  have hex : ∃ j : ℕ, x ≤ (δ ^ j) ^ m := ⟨t, ht⟩
  let j := Nat.find hex
  refine ⟨⟨j,Nat.lt_succ_of_le (Nat.find_min' hex ht)⟩,Nat.find_spec hex,?_⟩
  change (δ ^ j) ^ m ≤ _
  by_cases hj : j = 0
  · rw [hj, pow_zero, one_pow]
    exact one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hδ.le)
  · have he : (δ ^ (j-1)) ^ m < x :=
      lt_of_not_ge (Nat.find_min hex (show j-1 < j by omega))
    calc
      _ = (δ ^ (j-1)) ^ m * δ ^ m := by
        rw [← mul_pow, ← pow_succ, Nat.sub_add_cancel (by omega)]
      _ ≤ _ := mul_le_mul_of_nonneg_right he.le (by positivity)

theorem grid_estimate (K : Type*) [Field K] [CharZero K]
    (hδ : 1 < δ) (ht : 0 < t)
    (hV : (Fintype.card (∀ i, I i) : ℝ)^h ≤ δ ^ t)
    (hd : (Fintype.card (Sym (∀ i, I i) h) : ℝ) ≤ δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m → ∀ X : (∀ i, Fin (m*h) → I i) → K,
      Invariant X → (rank X : ℝ) ≤ C * (δ ^ 5) ^ m * asymptoticRank X := by
  choose C hC hc using fun j : Fin (t+1) => sublevel K hδ (one_le_pow₀ hδ.le (n := j.val))
    (pow_le_pow_right₀ hδ.le (Nat.le_of_lt_succ j.isLt)) ht hV hd
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
  refine ⟨C j, hC j, fun m hm X hX => ?_⟩
  have hCj := hC j
  by_cases hne : X = 0
  · rw [(Tensor.rank_zero_iff _).mpr hne, Nat.cast_zero]
    exact mul_nonneg (by positivity) (asymptotic_nonneg X)
  have ha := one_le_asymptotic hne
  have htop : asymptoticRank X ≤ (δ ^ t) ^ m := calc
    _ ≤ (rank X : ℝ) := asymptotic_le_rank X
    _ ≤ (Fintype.card (∀ i, Fin (m*h) → I i) : ℝ) := Nat.cast_le.mpr (rank_le_card X)
    _ = ((Fintype.card (∀ i, I i) : ℝ)^h)^m := by
      rw [card_words, Nat.cast_pow, Nat.mul_comm, pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hV _
  obtain ⟨l,hl,hδl⟩ := grid_point hδ ha htop
  have hp : coords X ≠ 0 := by
    intro h
    apply hne
    rw [← Tensor.rank_zero_iff, ← rank_lift_coords hX, h]
    exact (Tensor.rank_zero_iff _).mpr rfl
  rw [← rank_lift_coords hX]
  refine le_trans (hc l m hm (coords X) (symmetric_coords hX) hp
    ((asymptotic_lift_coords hX).trans hl)) ?_
  rw [mul_pow]
  calc
    _ ≤ C j * (asymptoticRank X * δ ^ m * (δ ^ 4) ^ m) := by
      have hc' := hC l
      exact mul_le_mul (hj l (Finset.mem_univ _))
        (mul_le_mul_of_nonneg_right hδl (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [show (5 : ℕ) = 4+1 from rfl, pow_succ, mul_pow]; ring

theorem profile_le (A : Type*) [Fintype A] [DecidableEq A] (h : ℕ) :
    Fintype.card (Sym A h) ≤ (h+1) ^ Fintype.card A := by
  let v : Sym A h → A → Fin (h+1) := fun s a =>
    ⟨Multiset.count a (s : Multiset A),Nat.lt_succ_of_le
      ((Multiset.count_le_card a _).trans_eq s.prop)⟩
  have hinj : Function.Injective v := fun _ _ he => Sym.ext (Multiset.ext.mpr
    fun a => congrArg Fin.val (congrFun he a))
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective v hinj

theorem choose_block (A : Type*) [Fintype A] [DecidableEq A] {u : ℝ} (hu : 1 < u) :
    ∃ h : ℕ, 0 < h ∧ (Fintype.card (Sym A h) : ℝ) ≤ u ^ h := by
  have hu' : 0 < u := by positivity
  have ev := (tendsto_pow_const_div_const_pow_of_one_lt (Fintype.card A) hu).eventually
    (gt_mem_nhds (show (0 : ℝ) < u⁻¹ by positivity))
  obtain ⟨n,hn,he⟩ := ((Filter.eventually_gt_atTop 1).and ev).exists
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine ⟨h,by omega,(Nat.cast_le.mpr (profile_le A h)).trans ?_⟩
  rw [Nat.cast_pow]
  have hh := (div_lt_iff₀ (show 0 < u ^ (h+1) by positivity)).mp he
  rw [pow_succ, mul_comm _ u, ← mul_assoc, inv_mul_cancel₀ hu'.ne', one_mul] at hh
  exact hh.le

end Block
end InvariantTensorRank
