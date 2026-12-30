module
public import SpechtRankExponents.BlockTransfer

/-! The three resource constraints for the finite block formula.
The evaluation problem (s = 0) has no window cost. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Real
namespace SpechtRankExponents.Block

variable {α s x : ℝ} {n d i : ℕ}

def fee (s : ℝ) (d : ℕ) := if s = 0 then 0 else logb 2 (d+1)

theorem fee_nonneg (s : ℝ) (d : ℕ) : 0 ≤ fee s d := by
  unfold fee
  split
  · exact le_rfl
  · exact logb_nonneg (by norm_num) (by simp)

structure Fits (α s : ℝ) (n d i : ℕ) (x : ℝ) : Prop where
  degree : 0 < d
  stable : 6*d ≤ n
  index : i ≤ d
  pos : 0 < x
  count : x*d ≤ α/2
  spare : x*(n-6*(d:ℝ)) ≤ 1-3*α
  order : x*i ≤ s*α/2

theorem Fits.mass (h : Fits α s n d i x) : x*n ≤ 1 := by
  linarith [h.count,h.spare]

theorem Fits.face (h : Fits α s n d i x) (ha : α = 1/3) : n = 6*d := by
  have hn : (n:ℝ) ≤ 6*d := by
    apply le_of_mul_le_mul_left _ h.pos
    linarith [h.spare]
  exact le_antisymm (by exact_mod_cast hn) h.stable

theorem Fits.zero (h : Fits α s n d i x) (hs : s = 0) : i = 0 := by
  have hi : (i:ℝ) ≤ 0 := by
    apply le_of_mul_le_mul_left _ h.pos
    simp [hs] at *
    simpa [hs] using h.order
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast hi)

/-- The minimum in (11), with a vacuous ratio omitted. -/
def capacity (α s : ℝ) (n d i : ℕ) : ℝ :=
  let a := α / 2 / d
  min a (min (if n=6*d then a else (1-3*α)/(n-6*(d:ℝ)))
    (if i=0 then a else s*α/2/i))

theorem fits_iff_capacity (hd : 0 < d) (hn : 6*d ≤ n) (hi : i ≤ d)
    (hx : 0 < x) (ha : α ≤ 1/3) (hs : 0 ≤ s*α) :
    Fits α s n d i x ↔ x ≤ capacity α s n d i := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  simp only [capacity,le_min_iff]
  constructor
  · intro h
    have h₁ := (le_div_iff₀ hd').mpr h.count
    refine ⟨h₁,?_,?_⟩
    · split
      · exact h₁
      · rename_i hne
        exact (le_div_iff₀ (sub_pos.mpr (by exact_mod_cast (show 6*d < n by omega)))).mpr h.spare
    · split
      · exact h₁
      · rename_i hne
        exact (le_div_iff₀ (by exact_mod_cast (show 0 < i by omega))).mpr h.order
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨hd,hn,hi,hx,(le_div_iff₀ hd').mp h₁,?_,?_⟩
    · split at h₂
      · rename_i he
        rw [he]; push_cast; linarith
      · rename_i hne
        exact (le_div_iff₀ (sub_pos.mpr (by exact_mod_cast (show 6*d < n by omega)))).mp h₂
    · split at h₃
      · rename_i he
        rw [he]; push_cast; linarith
      · rename_i hne
        exact (le_div_iff₀ (by exact_mod_cast (show 0 < i by omega))).mp h₃

def scores (φ : Point) (α : ℝ) (p : P1) (s : ℝ) : Set ℝ :=
  {z | z=0 ∨ ∃ (n d i : ℕ) (x : ℝ), Fits α s n d i x ∧
    z = x * (jetLog φ n (2*d) p i - fee s d)}

def envelope (φ : Point) (α : ℝ) (p : P1) (s : ℝ) := sSup (scores φ α p s)

theorem scores_le (φ : Point) (α : ℝ) (p : P1) (s : ℝ) :
    ∀ z ∈ scores φ α p s, z ≤ 1 := by
  rintro z (rfl | ⟨n,d,i,x,h,rfl⟩)
  · exact zero_le_one
  have hv := (jet_bounds φ (N := n) (t := 2*d) (by have := h.stable; omega)
    p (i := i) (by have := h.index; omega)).2
  exact (mul_le_mul_of_nonneg_left ((sub_le_self _ (fee_nonneg s d)).trans hv) h.pos.le).trans h.mass

theorem scores_bdd (φ : Point) (α : ℝ) (p : P1) (s : ℝ) :
    BddAbove (scores φ α p s) := ⟨1,fun _ => scores_le φ α p s _⟩

theorem scores_nonempty (φ : Point) (α : ℝ) (p : P1) (s : ℝ) :
    (scores φ α p s).Nonempty := ⟨0,Or.inl rfl⟩

theorem envelope_bounds (φ : Point) (α : ℝ) (p : P1) (s : ℝ) :
    0 ≤ envelope φ α p s ∧ envelope φ α p s ≤ 1 :=
  ⟨le_csSup (scores_bdd φ α p s) (Or.inl rfl),
    csSup_le (scores_nonempty φ α p s) (scores_le φ α p s)⟩

theorem Fits.score (h : Fits α s n d i x) (φ : Point) (p : P1) :
    x * (jetLog φ n (2*d) p i - fee s d) ≤ envelope φ α p s :=
  le_csSup (scores_bdd φ α p s) (Or.inr ⟨n,d,i,x,h,rfl⟩)

end SpechtRankExponents.Block
