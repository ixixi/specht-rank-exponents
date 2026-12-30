module
public import SpechtRankExponents.LimitFrame
public import SpechtRankExponents.LimitFormula
public import SpechtRankExponents.FixedContinuity

/-! The supremum norm and a common modulus in the order parameter. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Filter Topology
namespace SpechtRankExponents.Block

variable {α ε : ℝ} {N t : ℕ → ℕ}

def gridErrors (φ : Point) (α : ℝ) (n r : ℕ) : Set ℝ :=
  {e | ∃ (p : P1) (k : ℕ), k ≤ r/2 ∧ e =
    |headLog φ n r p k / n - envelope φ α p ((k:ℝ)/(r/2:ℕ))|}

theorem Sizes.uniform_sup (φ : Point) (h : Sizes α N t) :
    Tendsto (fun l => sSup (gridErrors φ α (N l) (t l))) atTop (𝓝 0) := by
  have hn (n r : ℕ) : (gridErrors φ α n r).Nonempty :=
    ⟨_,none,0,Nat.zero_le _,rfl⟩
  have hu {n r : ℕ} {δ : ℝ} (hg : GridApprox φ (envelope φ α) n r δ) :
      ∀ e ∈ gridErrors φ α n r, e ≤ δ := by
    rintro e ⟨p,k,hk,rfl⟩
    exact (hg p k hk).le
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
  · filter_upwards [h.grid φ zero_lt_one] with l hl
    exact ha.trans_le ((abs_nonneg _).trans (le_csSup ⟨1,fun _ => hu hl _⟩
      (show _ ∈ gridErrors φ α (N l) (t l) from ⟨none,0,Nat.zero_le _,rfl⟩)))
  · filter_upwards [h.grid φ (_root_.half_pos ha)] with l hl
    exact (csSup_le (hn _ _) (hu hl)).trans_lt (half_lt_self ha)

theorem uniform_in_order (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p, ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1,
      |s-u| < δ → |envelope φ α p s - envelope φ α p u| < ε :=
  (jet_profile φ ha ha').uniform he

end SpechtRankExponents.Block
