module
public import SpechtRankExponents.LimitPacking

/-! The upper and lower estimates for even degrees on the interior and exact face. -/
@[expose] public section
noncomputable section
open Filter Topology Real SpechtRankSeparation
namespace SpechtRankExponents.Block

variable {α s x y : ℝ} {n d i : ℕ} {N D K : ℕ → ℕ}

/-- Exact input (10), restricted to the coefficient arrays used below. -/
def WindowAt (φ : Point) (p : P1) : Prop :=
  ∀ n d m : ℕ, 0 < d → 6*d ≤ n → 0 < m → ∀ i ≤ d,
    ∃ h : ℕ, m*i ≤ h+d ∧ h ≤ m*i+d ∧ m *
      (jetLog φ n (2*d) p i - logb 2 (d+1)) ≤
      logb 2 (φ.val (powerCoefficient (jetArray n d p) m h))

theorem residual {N t D m n d : ℕ} (hN : 3*t ≤ N) (ht : D = t/2)
    (hn : 6*d ≤ n) (hd : m*d ≤ D) (hs : m*(n-6*d) ≤ N-3*t) :
    ∃ r u, N = m*n+r ∧ t = m*(2*d)+u ∧ 3*u ≤ r ∧ D = m*d+u/2 := by
  rw [Nat.mul_sub, Nat.mul_left_comm m 6] at hs
  have hh := Nat.mul_le_mul_left m hn
  rw [Nat.mul_left_comm m 6] at hh
  rw [Nat.mul_left_comm m 2]
  exact ⟨N-m*n,t-2*(m*d),by omega,by omega,by omega,by omega⟩

theorem block_lower (φ : Point) (p : P1) {N t k m : ℕ} (hN : 3*t ≤ N) (hk : k ≤ t/2)
    (hx : Fits α s n d i x) (hW : s ≠ 0 → WindowAt φ p) (hm : 0 < m)
    (hd : m*d+2*d ≤ t/2) (hc : m*(n-6*d) ≤ N-3*t) (ho : s ≠ 0 → m*i+d ≤ k) :
    m * (jetLog φ n (2*d) p i - fee s d) ≤
      headLog φ N t p k + logb 2 ((t/2:ℕ)+1) := by
  obtain ⟨r,u,hr,hu,hs,he⟩ := residual hN rfl hx.stable (show m*d ≤ t/2 by omega) hc
  by_cases hz : s = 0
  · rw [hx.zero hz, fee, ite_eq_left hz, sub_zero]
    apply (eval_log φ hr hu hs hx.stable p).trans
    exact (jet_head φ hN p (Nat.zero_le k) hk).trans
      (le_add_of_nonneg_right (logb_nonneg (by norm_num) (by simp)))
  · obtain ⟨h,hl,hh,hv⟩ := hW hz n d m hx.degree hx.stable hm i hx.index
    rw [fee,ite_eq_right hz]
    exact window_log φ hN p hr hu hs (by omega) (ho hz) hk hl hh hv

theorem Regime.lower (h : Regime α s N D K) (φ : Point) (p : P1)
    (hW : s ≠ 0 → WindowAt φ p) {a : ℝ} (ha : a < envelope φ α p s) :
    ∀ᶠ l in atTop, a < headLog φ (N l) (2*D l) p (K l) / N l := by
  by_cases ha' : a < 0
  · filter_upwards [h.valid] with l hv
    exact ha'.trans_le (div_nonneg (logb_nonneg (by norm_num)
      (head_one_le φ (by omega) p _)) (by positivity))
  obtain ⟨z,hz,haz⟩ := (lt_csSup_iff (scores_bdd φ α p s) (scores_nonempty φ α p s)).mp ha
  rcases hz with rfl | ⟨n,d,i,x,hx,rfl⟩
  · exact False.elim (ha' haz)
  let L := jetLog φ n (2*d) p i - fee s d
  have hL : 0 < L := pos_of_mul_pos_right ((not_lt.mp ha').trans_lt haz) hx.pos.le
  obtain ⟨y,hay,hyx⟩ := exists_between ((div_lt_iff₀ hL).mpr haz)
  have hy := (div_nonneg (not_lt.mp ha') hL.le).trans_lt hay
  let M := fun l => ⌊y * (N l:ℝ)⌋₊
  have hf : Tendsto (fun l => (M l:ℝ)/N l) atTop (𝓝 y) :=
    (tendsto_nat_floor_mul_div_atTop hy.le).comp h.large_real
  have hlim := ((hf.mul_const L).sub h.log_small).eventually
    (lt_mem_nhds (show a < y*L-0 by rw [sub_zero]; exact (div_lt_iff₀ hL).mp hay))
  filter_upwards [h.pack hx hy hyx, h.valid, h.large_pos, hlim] with l hfit hv hn hlt
  obtain ⟨hm,hd,hc,ho⟩ := hfit (M l) rfl
  have he := block_lower φ p (N := N l) (t := 2*D l) (k := K l) (by omega)
    (by omega) hx hW hm (by omega) (by rw [show 3*(2*D l)=6*D l by omega]; exact hc) ho
  rw [show 2*D l/2 = D l by omega] at he
  change a < (M l:ℝ)/N l * L - logb 2 ((D l:ℝ)+1) / N l at hlt
  rw [div_mul_eq_mul_div, ← sub_div] at hlt
  exact hlt.trans_le (div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr he) hn.le)

theorem Regime.upper (h : Regime α s N D K) (φ : Point) (p : P1)
    (hface : α = 1/3 → ∀ᶠ l in atTop, N l = 6*D l)
    (hzero : s = 0 → ∀ᶠ l in atTop, K l = 0)
    {a : ℝ} (ha : envelope φ α p s < a) :
    ∀ᶠ l in atTop, headLog φ (N l) (2*D l) p (K l) / N l < a := by
  have ha' := (envelope_bounds φ α p s).1.trans_lt ha
  obtain ⟨y,hy,hy'⟩ := exists_between ((div_lt_one ha').mpr ha)
  have hy₀ := (div_nonneg (envelope_bounds φ α p s).1 ha'.le).trans_lt hy
  have hh := (div_lt_iff₀ ha').mp hy
  have hlim := (h.log_small.const_mul y).eventually
    (gt_mem_nhds (show y*0 < y*a-envelope φ α p s by linarith))
  filter_upwards [h.self_test hface hzero hy₀ hy', h.large_pos, hlim] with l hfit hn hlt
  obtain ⟨i,hi,he⟩ := head_realized φ (N l) (2*D l) p (K l)
  have hsc := (hfit i hi).score φ p
  have hfee : fee s (D l) ≤ logb 2 ((D l:ℝ)+1) := by
    unfold fee
    split
    · exact logb_nonneg (by norm_num) (by simp)
    · exact le_rfl
  have hsc' := (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hfee (jetLog φ (N l) (2*D l) p i)) (div_pos hy₀ hn).le).trans hsc
  rw [← he,mul_sub,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_div_assoc,mul_div_assoc] at hsc'
  change y*(logb 2 ((D l:ℝ)+1)/N l) < y*a-envelope φ α p s at hlt
  apply lt_of_mul_lt_mul_left _ hy₀.le
  linarith

theorem Regime.limit (h : Regime α s N D K) (φ : Point) (p : P1)
    (hW : s ≠ 0 → WindowAt φ p)
    (hface : α = 1/3 → ∀ᶠ l in atTop, N l = 6*D l)
    (hzero : s = 0 → ∀ᶠ l in atTop, K l = 0) :
    Tendsto (fun l => headLog φ (N l) (2*D l) p (K l) / N l)
      atTop (𝓝 (envelope φ α p s)) :=
  tendsto_order.mpr ⟨fun _ => h.lower φ p hW,fun _ => h.upper φ p hface hzero⟩

end SpechtRankExponents.Block
