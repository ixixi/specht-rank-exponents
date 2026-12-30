module
public import SpechtRankExponents.LimitEnvelope

/-! The equivalent formula with maximum admissible repetition rates
and positive parts, including the zero-length case. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Real
namespace SpechtRankExponents.Block

variable {α s : ℝ} {n d i : ℕ}

theorem capacity_pos_iff (ha : 0 < α) (ha' : α ≤ 1/3) (hs : 0 ≤ s)
    (hd : 0 < d) (hn : 6*d ≤ n) :
    0 < capacity α s n d i ↔ (α = 1/3 → n = 6*d) ∧ (s = 0 → i = 0) := by
  have h₀ : 0 < α / 2 / d := by positivity
  simp only [capacity,lt_min_iff,h₀,true_and]
  constructor
  · rintro ⟨hx,hy⟩
    constructor
    · intro he
      by_contra hne
      rw [ite_eq_right hne,he,show (1:ℝ)-3*(1/3)=0 by norm_num,zero_div] at hx
      exact lt_irrefl _ hx
    · intro he
      by_contra hne
      rw [ite_eq_right hne,he,zero_mul,zero_div,zero_div] at hy
      exact lt_irrefl _ hy
  · rintro ⟨hn',hi⟩
    constructor
    · split
      · exact h₀
      rename_i hne
      have hα := lt_of_le_of_ne ha' (mt hn' hne)
      exact div_pos (by linarith) (sub_pos.mpr (by exact_mod_cast (show 6*d < n by omega)))
    · split
      · exact h₀
      rename_i hne
      have hs' := lt_of_le_of_ne hs (Ne.symm (mt hi hne))
      positivity

def rates (φ : Point) (α : ℝ) (p : P1) (s : ℝ) : Set ℝ :=
  {z | ∃ n d i : ℕ, 0 < d ∧ 6*d ≤ n ∧ i ≤ d ∧
    (α = 1/3 → n = 6*d) ∧ (s = 0 → i = 0) ∧
    z = capacity α s n d i * max (jetLog φ n (2*d) p i - fee s d) 0}

theorem envelope_formula (φ : Point) (p : P1) (ha : 0 < α) (ha' : α ≤ 1/3) (hs : 0 ≤ s) :
    envelope φ α p s = sSup (rates φ α p s) := by
  have hle : ∀ z ∈ rates φ α p s, z ≤ envelope φ α p s := by
    rintro z ⟨n,d,i,hd,hn,hi,hf,hz,rfl⟩
    have hx := (capacity_pos_iff ha ha' hs hd hn).mpr ⟨hf,hz⟩
    have h := (fits_iff_capacity hd hn hi hx ha' (mul_nonneg hs ha.le)).mpr le_rfl
    rcases le_total 0 (jetLog φ n (2*d) p i - fee s d) with h₁|h₁
    · rw [max_eq_left h₁]
      exact h.score φ p
    · rw [max_eq_right h₁,mul_zero]
      exact (envelope_bounds φ α p s).1
  have hb : BddAbove (rates φ α p s) := ⟨_,fun _ => hle _⟩
  let z := capacity α s 6 1 0 * max (jetLog φ 6 (2*1) p 0 - fee s 1) 0
  have hz : z ∈ rates φ α p s := ⟨6,1,0,by decide,by decide,by decide,fun _ => rfl,fun _ => rfl,rfl⟩
  have hz₀ : 0 ≤ z := mul_nonneg
    ((capacity_pos_iff ha ha' hs (by decide : 0 < (1:ℕ)) (by decide : 6*1 ≤ 6)).mpr
      ⟨fun _ => rfl,fun _ => rfl⟩).le (le_max_right _ _)
  refine le_antisymm (csSup_le (scores_nonempty φ α p s) ?_) (csSup_le ⟨z,hz⟩ hle)
  rintro a (rfl|⟨n,d,i,x,h,rfl⟩)
  · exact hz₀.trans (le_csSup hb hz)
  have hx := (fits_iff_capacity h.degree h.stable h.index h.pos ha' (mul_nonneg hs ha.le)).mp h
  exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) h.pos.le).trans
    ((mul_le_mul_of_nonneg_right hx (le_max_right _ _)).trans
      (le_csSup hb ⟨n,d,i,h.degree,h.stable,h.index,h.face,h.zero,rfl⟩))

end SpechtRankExponents.Block
