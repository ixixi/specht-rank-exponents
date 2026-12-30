module
public import SpechtRankExponents.BlockEmbed
public import SpechtRankExponents.LimitUniform

/-! Comparing arbitrary stable sizes to even sizes, exactly on the face
when the limiting density is one third. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Filter Topology Real
open scoped Classical
namespace SpechtRankExponents.Block

variable {α s : ℝ} {N t K : ℕ → ℕ}

def excess (α : ℝ) (N t : ℕ) := if α = 1/3 then N-3*t else 0

theorem Sizes.excess_small (h : Sizes α N t) :
    Tendsto (fun l => (excess α (N l) (t l):ℝ) / N l) atTop (𝓝 0) := by
  by_cases ha : α = 1/3
  · have ht := (tendsto_const_nhds (x := (1:ℝ))).sub (h.density.const_mul 3)
    rw [ha,show (1:ℝ)-3*(1/3)=0 by norm_num] at ht
    refine ht.congr' ?_
    filter_upwards [h.valid,h.large_pos] with l hl hp
    unfold excess
    rw [ite_eq_left ha,Nat.cast_sub hl, Nat.cast_mul,Nat.cast_ofNat,sub_div,
      div_self hp.ne',mul_div_assoc]
  · simp only [excess,ite_eq_right ha,Nat.cast_zero,zero_div]; exact tendsto_const_nhds

structure Round (φ : Point) (α : ℝ) (p : P1) (n r k u d j : ℕ) : Prop where
  stable : 6*d ≤ u
  order : j ≤ d
  face : α = 1/3 → u = 6*d
  zero : k = 0 → (p ≠ none ∨ r%2 = 0) → (p ≠ some (-1/4) ∨ α ≠ 1/3) → j = 0
  size : n ≤ u ∧ u ≤ n+4+4*excess α n r
  degree : r/2 ≤ d ∧ d ≤ r/2+1+excess α n r
  shift : k ≤ j ∧ j ≤ k+1+excess α n r
  cost : headLog φ n r p k ≤ 2 * logb 2 n + headLog φ u (2*d) p j

theorem round_exists (φ : Point) (α : ℝ) (p : P1) {n r k : ℕ} (hn : 3*r ≤ n)
    (hr : 0 < r/2) (hk : k ≤ r/2) :
    ∃ u d j, Round φ α p n r k u d j := by
  let g := excess α n r
  let l := (g+1)/2
  let v := 3*(r%2) + g%2
  let u := 4*l+(n+v)
  let d := l+(r+1)/2
  have huv : 3*(r+r%2) ≤ n+v := by unfold v; omega
  have hug : g ≤ n-3*r := by unfold g excess; split <;> omega
  have hu : 6*d ≤ u := by unfold u d v l; omega
  have hf : α = 1/3 → u = 6*d := by
    intro ha
    have he : g = n-3*r := ite_eq_left ha
    unfold u d v l
    omega
  obtain ⟨i,hi,hi₀,hi'⟩ := padding_log φ p hn (show r%2 ≤ 1 by omega)
    (show 3*(r%2) ≤ v by unfold v; omega) rfl rfl k
  obtain ⟨j,hj,hj₀,hj'⟩ := face_log φ p huv l (N := u) (t := 2*d)
    rfl (by unfold d; omega) (by omega) (k+i)
  refine ⟨u,d,k+i+j,hu,?_,hf,?_,?_,?_,?_,?_⟩
  · unfold d; omega
  · intro hz hp hw
    have hiz : i = 0 := by
      rcases hp with hp|hp
      · exact hi₀ hp
      · omega
    have hjz : j = 0 := by
      rcases hw with hw|hw
      · exact hj₀ hw
      · have he : g = 0 := ite_eq_right hw
        unfold l at hj
        omega
    rw [hz,hiz,hjz]
  · change n ≤ u ∧ u ≤ n+4+4*g
    unfold u v l
    omega
  · change r/2 ≤ d ∧ d ≤ r/2+1+g
    unfold d l
    omega
  · change k ≤ k+i+j ∧ k+i+j ≤ k+1+g
    unfold l at hj
    omega
  · have hh (a : ℕ) (ha : a+1 ≤ n) : logb 2 (a+1) ≤ logb 2 n :=
      (logb_le_logb (by norm_num) (by positivity)
        (by exact_mod_cast (show 0 < n by omega))).mpr (by exact_mod_cast ha)
    linarith [hh k (by omega), hh (k+i) (by omega)]

/-- The lower bound works directly at the given parity, including soft
approaches to the saturated face. -/
theorem Cut.lower (h : Cut α s N t K) (φ : Point) (p : P1)
    {a : ℝ} (ha : a < envelope φ α p s) :
    ∀ᶠ l in atTop, a < headLog φ (N l) (t l) p (K l) / N l := by
  by_cases ha' : a < 0
  · filter_upwards [h.valid] with l hv
    exact ha'.trans_le (div_nonneg (logb_nonneg (by norm_num) (head_one_le φ hv p _))
      (by positivity))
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
  have hlim := ((hf.mul_const L).sub h.log_small).eventually_const_lt
    (show a < y*L-0 by rw [sub_zero]; exact (div_lt_iff₀ hL).mp hay)
  have h1 : Fits α 1 n d 0 x :=
    ⟨hx.degree,hx.stable,Nat.zero_le _,hx.pos,hx.count,hx.spare,
      by simp; exact (half_pos h.pos).le⟩
  filter_upwards [h.regime.pack hx hy hyx, h.pack_eval h1 hy hyx, h.valid, h.index,
    h.large_pos, hlim] with l hfit hfit' hv hk hn hlt
  obtain ⟨hm,hd,_,ho⟩ := hfit (M l) rfl
  have hc := (hfit' (M l) rfl).2
  have he := block_lower φ p hv hk hx (fun _ => window_at φ p) hm hd hc ho
  rw [div_mul_eq_mul_div,← sub_div] at hlt
  exact hlt.trans_le (div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr he) hn.le)

end SpechtRankExponents.Block
