module
public import SpechtRankExponents.LimitCanonical

/-! Uniform repetition outside one finite exceptional set. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Filter Topology Real Finset
open scoped Classical
namespace SpechtRankExponents.Block

variable {α x y : ℝ} {N t : ℕ → ℕ} {n d i : ℕ}

/-- No evenness or exact-face condition on the ambient size. -/
theorem Sizes.pack_eval (h : Sizes α N t) (hx : Fits α 1 n d i x)
    (hy : 0 < y) (hyx : y < x) :
    ∀ᶠ l in atTop, ∀ m : ℕ, m = ⌊y * (N l:ℝ)⌋₊ →
      m*d ≤ t l/2 ∧ m*(n-6*d) ≤ N l-3*t l := by
  let M := fun l => ⌊y * (N l:ℝ)⌋₊
  have hf : Tendsto (fun l => (M l:ℝ)/N l) atTop (𝓝 y) :=
    (tendsto_nat_floor_mul_div_atTop hy.le).comp h.large_real
  have hd : (0:ℝ) < d := by exact_mod_cast hx.degree
  have ht := (hf.mul_const (d:ℝ)).eventually_lt h.half_density
    ((mul_lt_mul_of_pos_right hyx hd).trans_le hx.count)
  have hs : ∀ᶠ l in atTop, M l*(n-6*d) ≤ N l-3*t l := by
    rcases hx.stable.eq_or_lt with he | he
    · simp [he]
    have hg : (0:ℝ) < n-6*(d:ℝ) := sub_pos.mpr (by exact_mod_cast he)
    have hlt : y*(n-6*(d:ℝ)) + 3*α < 1 := by
      linarith [mul_lt_mul_of_pos_right hyx hg, hx.spare]
    have hz := ((hf.mul_const (n-6*(d:ℝ))).add
      (h.density.const_mul 3)).eventually_lt tendsto_const_nhds hlt
    filter_upwards [h.large_pos,hz] with l hN hle
    change (M l:ℝ)/N l * (n-6*(d:ℝ)) + 3*((t l:ℝ)/N l) < 1 at hle
    rw [div_mul_eq_mul_div,← mul_div_assoc,← add_div,div_lt_iff₀ hN,one_mul] at hle
    have hr : (M l:ℝ)*(↑(n-6*d:ℕ):ℝ) + 3*t l ≤ N l := by
      rw [Nat.cast_sub he.le]
      push_cast
      exact hle.le
    have h' : M l*(n-6*d)+3*t l ≤ N l := by exact_mod_cast hr
    omega
  filter_upwards [ht,hs,h.large_pos] with l hlt hs' hn m hm
  subst m
  refine ⟨?_, hs'⟩
  change (M l:ℝ) / N l * d < (↑(t l/2:ℕ):ℝ)/N l at hlt
  rw [div_mul_eq_mul_div,div_lt_div_iff_of_pos_right hn] at hlt
  exact_mod_cast hlt.le

theorem Sizes.eval_off_low (h : Sizes α N t) (φ : Point) (p : P1)
    {a : ℝ} (ha : a < envelope φ α p 1) :
    ∃ S : Finset P1, ∀ᶠ l in atTop, ∀ q ∉ S,
      a < jetLog φ (N l) (t l) q 0 / N l ∧ a < envelope φ α q 0 := by
  by_cases ha' : a < 0
  · refine ⟨∅,?_⟩
    filter_upwards [h.valid] with l hl q _
    exact ⟨ha'.trans_le (div_nonneg (jet_bounds φ hl q (Nat.zero_le _)).1 (by positivity)),
      ha'.trans_le (envelope_bounds φ α q 0).1⟩
  obtain ⟨z,hz,haz⟩ := (lt_csSup_iff (scores_bdd φ α p 1) (scores_nonempty φ α p 1)).mp ha
  rcases hz with rfl | ⟨n,d,i,x,hx,rfl⟩
  · exact False.elim (ha' haz)
  let L := jetLog φ n (2*d) p i - fee 1 d
  have hL : 0 < L := pos_of_mul_pos_right ((not_lt.mp ha').trans_lt haz) hx.pos.le
  obtain ⟨y,hay,hyx⟩ := exists_between ((div_lt_iff₀ hL).mpr haz)
  have hy := (div_nonneg (not_lt.mp ha') hL.le).trans_lt hay
  let M := fun l => ⌊y * (N l:ℝ)⌋₊
  have hf : Tendsto (fun l => (M l:ℝ)/N l) atTop (𝓝 y) :=
    (tendsto_nat_floor_mul_div_atTop hy.le).comp h.large_real
  have hlim := (hf.mul_const L).eventually_const_lt ((div_lt_iff₀ hL).mp hay)
  refine ⟨(low_finite φ hx.stable p hx.index).toFinset,?_⟩
  filter_upwards [h.pack_eval hx hy hyx,h.valid,hlim] with l hp hv hl q hq
  have hq' : q ∉ low φ n d p i := by simpa using hq
  refine ⟨?_,haz.trans_le (hx.off_low hq')⟩
  obtain ⟨hd,hc⟩ := hp (M l) rfl
  obtain ⟨r,u,hr,hu,hs,_⟩ := residual hv rfl hx.stable hd hc
  have hle := eval_log φ hr hu hs hx.stable q
  rw [div_mul_eq_mul_div] at hl
  exact hl.trans_le (div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (show L ≤ jetLog φ n (2*d) q 0 from not_lt.mp hq')
      (Nat.cast_nonneg (M l))).trans hle) (Nat.cast_nonneg _))

theorem Sizes.upper_all (h : Sizes α N t) (φ : Point) (p : P1)
    (hfull : Tendsto (fun l => headLog φ (N l) (t l) p (half t l) / N l)
      atTop (𝓝 (envelope φ α p 1)))
    {a : ℝ} (ha : envelope φ α p 1 < a) :
    ∀ᶠ l in atTop, ∀ q k, k ≤ t l/2 → headLog φ (N l) (t l) q k / N l < a := by
  have ht := h.log_small.add hfull
  rw [zero_add] at ht
  filter_upwards [h.valid,ht.eventually_lt_const ha] with l hv hl q k hk
  have hh := div_le_div_of_nonneg_right (full_compare φ hv q p hk) (Nat.cast_nonneg (N l))
  rw [add_div] at hh
  exact hh.trans_lt hl

end SpechtRankExponents.Block
