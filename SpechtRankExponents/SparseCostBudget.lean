module

public import SpechtRankExponents.SparseCostDefs
public import SpechtRankExponents.QuantitativeShares

/-! A support bound at one level works for the products at all lower levels. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace SpechtRankExponents.JetProfile

variable {D : ℕ} {c : ℕ → ℂ} {b : P1 → ℝ → ℝ} {g y z : ℝ}

theorem share_sum_mono (hb : JetProfile b g) (hz : z < g) (hy : y < g) (hzy : z ≤ y) :
    (∑ p ∈ hb.eligible hz, jetShare b z p) ≤ ∑ p ∈ hb.eligible hy, jetShare b y p := by
  have hsub := hb.eligible_mono hz hy hzy
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ hp _ => (hb.share_bounds hy hp).1))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨ht,hv⟩ := (hb.isGreatest_share ((hb.mem_eligible hz).mp hp)).1
  exact (hb.isGreatest_share ((hb.mem_eligible hy).mp (hsub hp))).2
    ⟨ht,(show b p (jetShare b z p) ≤ z from hv).trans hzy⟩

def sparseFraction (hb : JetProfile b g) (hy : y < g) : ℝ :=
  (1 - ∑ p ∈ hb.eligible hy, jetShare b y p) /
    max 1 (((hb.eligible hy).filter (fun p => p ≠ some 0 ∧ p ≠ none)).card : ℝ)

theorem sparseFraction_pos (hb : JetProfile b g) (hy : y < g)
    (hs : (∑ p ∈ hb.eligible hy, jetShare b y p) < 1) :
    0 < hb.sparseFraction hy :=
  div_pos (sub_pos.mpr hs) (lt_of_lt_of_le one_pos (le_max_left _ _))

theorem sparse_budget (hb : JetProfile b g) (hz : z < g) (hy : y < g) (hzy : z ≤ y)
    (hc : ((coeffSupport D c).card : ℝ) ≤ hb.sparseFraction hy * D) :
    ((hb.eligible hz).filter (fun p => p ≠ some 0 ∧ p ≠ none)).card *
      (coeffSupport D c).card ≤ D+1 - ∑ p ∈ hb.eligible hz, allowedLength b z D p := by
  let R (S : Finset P1) := (S.filter (fun p => p ≠ some 0 ∧ p ≠ none)).card
  let q := max 1 (R (hb.eligible hy) : ℝ)
  have hr : R (hb.eligible hz) ≤ R (hb.eligible hy) := by
    apply card_le_card
    intro p hp
    obtain ⟨he,hn⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hb.eligible_mono hz hy hzy he,hn⟩
  have hq : 0 < q := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [sparseFraction,div_mul_eq_mul_div,le_div_iff₀' hq] at hc
  have hm := (mul_le_mul_of_nonneg_right
    ((Nat.cast_le (α := ℝ)).mpr hr |>.trans (le_max_right 1 _))
    (Nat.cast_nonneg (coeffSupport D c).card)).trans hc
  have hk := (hb.total_length_le hz D).trans
    (mul_le_mul_of_nonneg_left (hb.share_sum_mono hz hy hzy) (Nat.cast_nonneg D))
  have hl : (R (hb.eligible hz):ℝ) * (coeffSupport D c).card +
      ↑(∑ p ∈ hb.eligible hz, allowedLength b z D p) ≤ (D:ℝ) := by
    linarith only [hm,hk]
  have ht : R (hb.eligible hz) * (coeffSupport D c).card +
      (∑ p ∈ hb.eligible hz, allowedLength b z D p) ≤ D := by exact_mod_cast hl
  exact Nat.le_sub_of_add_le (ht.trans (Nat.le_succ D))

end SpechtRankExponents.JetProfile
