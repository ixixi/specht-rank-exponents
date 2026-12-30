module
public import SpechtRankExponents.LimitPositive
public import SpechtRankExponents.BoundaryW

/-! The saturated face at the disjointness point and evaluation
in every chart, excluding odd degree at infinity. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Filter Topology Real
open scoped Classical
namespace SpechtRankExponents.Block

variable {α : ℝ} {N t : ℕ → ℕ}

theorem head_zero (φ : Point) (n r : ℕ) (p : P1) :
    headLog φ n r p 0 = jetLog φ n r p 0 := by
  obtain ⟨i,hi,he⟩ := head_realized φ n r p 0
  rwa [Nat.eq_zero_of_le_zero hi] at he

theorem round_evaluation (φ : Point) (α : ℝ) (p : P1) {n r : ℕ}
    (hn : 3*r ≤ n) (hr : 0 < r/2) (hp : p ≠ none ∨ r%2 = 0) :
    ∃ u d, Round φ α p n r 0 u d 0 := by
  by_cases hw : p ≠ some (-1/4) ∨ α ≠ 1/3
  · obtain ⟨u,d,j,h⟩ := round_exists φ α p hn hr (Nat.zero_le _)
    rw [h.zero rfl hp hw] at h
    exact ⟨u,d,h⟩
  push Not at hw
  obtain ⟨rfl,rfl⟩ := hw
  let w : P1 := some (-1/4)
  let a := (n+2)/3 + r%2
  let d := a - (r+r%2)/2
  have hn' : 3*(r+r%2) ≤ n+3*(r%2) := by omega
  have ha : n+3*(r%2) ≤ 3*a := by unfold a; omega
  obtain ⟨i,_,hi,hc⟩ := padding_log φ w hn (show r%2 ≤ 1 by omega) (le_refl _) rfl rfl 0
  rw [hi (by simp [w]), Nat.add_zero, Nat.cast_zero,zero_add,logb_one,zero_add,head_zero,
    head_zero] at hc
  have he := hc.trans (eval_W_le φ hn' ha)
  rw [show 2*a-(r+r%2)=2*d by unfold d; omega] at he
  refine ⟨6*d,d,le_rfl,Nat.zero_le _,fun _ => rfl,fun _ _ _ => rfl,?_,?_,?_,?_⟩
  · rw [excess,ite_eq_left rfl]
    unfold d a
    omega
  · rw [excess,ite_eq_left rfl]
    unfold d a
    omega
  · exact ⟨le_rfl,Nat.zero_le _⟩
  · rw [head_zero,head_zero,show 6*d=3*(2*d) by omega]
    exact he.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num)
      (logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega)))))

theorem Sizes.eval_regular (h : Sizes α N t) (φ : Point) (p : P1)
    (hp : ∀ᶠ l in atTop, p ≠ none ∨ t l%2 = 0) :
    Tendsto (fun l => headLog φ (N l) (t l) p 0 / N l)
      atTop (𝓝 (envelope φ α p 0)) := by
  have hh (l : ℕ) : ∃ u d, 3*t l ≤ N l → 0 < t l/2 → (p ≠ none ∨ t l%2 = 0) →
      Round φ α p (N l) (t l) 0 u d 0 := by
    by_cases hv : 3*t l ≤ N l ∧ 0 < t l/2 ∧ (p ≠ none ∨ t l%2 = 0)
    · obtain ⟨u,d,hr⟩ := round_evaluation φ α p hv.1 hv.2.1 hv.2.2
      exact ⟨u,d,fun _ _ _ => hr⟩
    · exact ⟨0,0,fun h₁ h₂ h₃ => (hv ⟨h₁,h₂,h₃⟩).elim⟩
  choose U D hj using hh
  have hr : ∀ᶠ l in atTop, Round φ α p (N l) (t l) 0 (U l) (D l) 0 := by
    filter_upwards [h.valid,h.half_pos,hp] with l hv hd hx using hj l hv hd hx
  obtain ⟨hu,hrat⟩ := h.zero_cut.regime_round (J := fun _ => 0) hr
  have hf (he : α = 1/3) := hr.mono fun _ hl => hl.face he
  have hl := hu.limit φ p (fun _ => window_at φ p) hf (fun _ => Eventually.of_forall fun _ => rfl)
  have ht := ((logb_nat_small.comp h.large).const_mul 2).add (hl.mul hrat)
  rw [mul_zero,zero_add,mul_one] at ht
  refine tendsto_order.mpr ⟨fun _ => h.zero_cut.lower φ p,fun a ha => ?_⟩
  filter_upwards [hr,hu.large_pos,ht.eventually_lt_const ha] with l hh' hup hlt
  simp only [Function.comp_apply] at hlt
  rw [div_mul_div_cancel₀ hup.ne',← mul_div_assoc,← add_div] at hlt
  exact (div_le_div_of_nonneg_right hh'.cost (Nat.cast_nonneg _)).trans_lt hlt

end SpechtRankExponents.Block
