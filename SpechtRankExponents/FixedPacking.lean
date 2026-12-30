module
public import SpechtRankExponents.LimitScale

/-! Keeping an even block fixed as the ambient degrees run through both parities. -/
@[expose] public section
noncomputable section
open Filter Topology Real
namespace SpechtRankExponents.Block

variable {α ρ ε y : ℝ} {n d : ℕ} {N t : ℕ → ℕ}

theorem Sizes.block_remainder (h : Sizes α N t) (hn : 6*d ≤ n)
    (hy : 0 < y) (hs : y * (n - 6 * (d:ℝ)) < 1 - 3*α ∨ n = 6*d) :
    ∀ᶠ l in atTop, ∀ m : ℕ, m = ⌊y * (N l:ℝ)⌋₊ → m*d ≤ t l / 2 →
      ∃ r s, N l = m*n+r ∧ t l = m*(2*d)+s ∧ 3*s ≤ r := by
  let M := fun l => ⌊y * (N l:ℝ)⌋₊
  have hf : Tendsto (fun l => (M l:ℝ)/N l) atTop (𝓝 y) :=
    (tendsto_nat_floor_mul_div_atTop hy.le).comp h.large_real
  have hsp : ∀ᶠ l in atTop, M l*(n-6*d)+3*t l ≤ N l := by
    rcases hs with hs | hs
    · have ht : y * (n - 6*(d:ℝ)) + 3*α < 1 := by linarith
      have hl := ((hf.mul_const (n-6*(d:ℝ))).add
        (h.density.const_mul 3)).eventually_lt tendsto_const_nhds ht
      filter_upwards [h.large_pos,hl] with l hN hl
      change (M l:ℝ)/N l * (n-6*(d:ℝ)) + 3*((t l:ℝ)/N l) < 1 at hl
      rw [div_mul_eq_mul_div,← mul_div_assoc,← add_div,div_lt_iff₀ hN,one_mul] at hl
      have he : (M l:ℝ)*↑(n-6*d:ℕ)+3*t l ≤ N l := by
        rw [Nat.cast_sub hn]
        push_cast
        exact hl.le
      exact_mod_cast he
    · simpa only [hs,tsub_self,mul_zero,zero_add] using h.valid
  filter_upwards [hsp] with l hl m hm hmd
  change m = M l at hm
  rw [← hm,Nat.mul_sub] at hl
  have ha : m*(2*d) = 2*(m*d) := by ring
  have hb : m*(6*d) = 6*(m*d) := by ring
  refine ⟨N l-m*n,t l-m*(2*d),by omega,by omega,by omega⟩

/-- The block degree and size are independent of the outer limit.
The first slack pays for the inverse theorem, the second for rounding. -/
theorem Sizes.fixed_pack (h : Sizes α N t) (hρ : 0 < ρ) (hρ' : 3*ρ < 1)
    (hε : 1 < (1+ε)*(1-3*ρ)) (hx : Fits α 1 n d 0 ((1-ρ)/n)) :
    ∀ᶠ l in atTop, ∃ m r s : ℕ, 0 < m ∧
      ((m*d:ℕ):ℝ) ≤ (1-ρ)*(t l/2:ℕ) ∧
      N l = m*n+r ∧ t l = m*(2*d)+s ∧ 3*s ≤ r ∧
      (N l:ℝ) < (1+ε)*(m:ℝ)*n := by
  have hd := hx.degree
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := hx.stable; omega)
  let y := (1-3*ρ)/n
  have hy : 0 < y := div_pos (by linarith) hn
  have hyr : y < (1-ρ) * ((1-ρ)/n) := by
    rw [← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right hn).mpr (by nlinarith [sq_nonneg ρ])
  have hys : y < (1-ρ)/n := (div_lt_div_iff_of_pos_right hn).mpr (by linarith)
  have hs : y * (n - 6*(d:ℝ)) < 1 - 3*α ∨ n = 6*d := by
    rcases hx.stable.eq_or_lt with he | he
    · exact Or.inr he.symm
    · exact Or.inl ((mul_lt_mul_of_pos_right hys
        (sub_pos.mpr (by exact_mod_cast he))).trans_le hx.spare)
  have hc : y*d < (1-ρ)*(α/2) := by
    refine (mul_lt_mul_of_pos_right hyr (by positivity : (0:ℝ) < d)).trans_le ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hx.count (by linarith)
  let M := fun l => ⌊y * (N l:ℝ)⌋₊
  have hf : Tendsto (fun l => (M l:ℝ)/N l) atTop (𝓝 y) :=
    (tendsto_nat_floor_mul_div_atTop hy.le).comp h.large_real
  have hm : ∀ᶠ l in atTop, 0 < M l :=
    ((tendsto_nat_floor_mul_atTop y hy).comp h.large).eventually (eventually_gt_atTop 0)
  have hcount := (hf.mul_const (d:ℝ)).eventually_lt (h.half_density.const_mul (1-ρ)) hc
  have hlt : 1 < (1+ε)*y*n := by
    rw [mul_assoc,show y*(n:ℝ) = 1-3*ρ by exact div_mul_cancel₀ _ hn.ne']
    exact hε
  have hrate := ((hf.const_mul (1+ε)).mul_const (n:ℝ)).eventually_const_lt hlt
  filter_upwards [hm,hcount,hrate,h.large_pos,h.block_remainder hx.stable hy hs]
    with l hm hc hr hN hb
  change (M l:ℝ)/N l*d < (1-ρ)*(↑(t l/2:ℕ)/(N l:ℝ)) at hc
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_lt_div_iff_of_pos_right hN] at hc
  have hh : (M l:ℝ)*d ≤ (t l/2:ℕ) :=
    hc.le.trans (mul_le_of_le_one_left (by positivity) (by linarith))
  obtain ⟨r,s,h₁,h₂,h₃⟩ := hb (M l) rfl (by exact_mod_cast hh)
  change 1 < (1+ε)*((M l:ℝ)/N l)*n at hr
  rw [← mul_div_assoc,div_mul_eq_mul_div,lt_div_iff₀ hN,one_mul] at hr
  exact ⟨M l,r,s,hm,by simpa only [Nat.cast_mul] using hc.le,h₁,h₂,h₃,hr⟩

end SpechtRankExponents.Block
