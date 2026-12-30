module

public import SpechtRankExponents.FixedConclusions

/-! Scaling the block rate yields a quantitative estimate for the total
share below the top. No concavity or uniformity in the point is used. -/
@[expose] public section
noncomputable section
open Finset SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents

variable {α s t x r g y z : ℝ} {n d i : ℕ} {b : P1 → ℝ → ℝ}

theorem JetProfile.eligible_mono (hb : JetProfile b g) (hy : y < g) (hz : z < g)
    (hyz : y ≤ z) : hb.eligible hy ⊆ hb.eligible hz :=
  fun _ hp => (hb.mem_eligible hz).mpr (((hb.mem_eligible hy).mp hp).trans hyz)

namespace Block

theorem Fits.scale_rate (h : Fits α t n d i x) (hr : 0 < r) (hr' : r ≤ 1) :
    Fits α (r*t) n d i (r*x) := by
  have hx := mul_le_of_le_one_left h.pos.le hr'
  have hn : (6:ℝ)*d ≤ n := by exact_mod_cast h.stable
  refine ⟨h.degree,h.stable,h.index,mul_pos hr h.pos,
    (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _)).trans h.count,
    (mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hn)).trans h.spare,?_⟩
  rw [mul_assoc, mul_assoc r t, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h.order hr.le

theorem envelope_scale (φ : Point) (α : ℝ) (p : P1)
    (ht : 0 < t) (hr : 0 < r) (hr' : r ≤ 1) :
    r * envelope φ α p t ≤ envelope φ α p (r*t) := by
  apply (le_div_iff₀' hr).mp
  refine csSup_le (scores_nonempty φ α p t) ?_
  rintro z (rfl | ⟨n,d,i,x,h,rfl⟩)
  · exact div_nonneg (envelope_bounds _ _ _ _).1 hr.le
  apply (le_div_iff₀' hr).mpr
  have hf : fee (r*t) d = fee t d := by
    simp [fee,ht.ne',hr.ne']
  rw [← mul_assoc, ← hf]
  exact (h.scale_rate hr hr').score φ p

theorem envelope_ratio (φ : Point) (α : ℝ) (p : P1) (hs : 0 < s) (hst : s ≤ t) :
    s / t * envelope φ α p t ≤ envelope φ α p s := by
  have ht := hs.trans_le hst
  have h := envelope_scale φ α p ht (div_pos hs ht) ((div_le_one ht).mpr hst)
  rwa [div_mul_cancel₀ _ ht.ne'] at h

theorem eligible_empty_of_neg (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) (hy : y < 0) :
    (jet_profile φ ha ha').eligible (hy.trans_le (envelope_bounds _ _ _ _).1) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  exact hy.not_ge ((envelope_bounds _ _ _ _).1.trans
    (((jet_profile φ ha ha').mem_eligible _).mp hp))

/-- If a collection of shares used more than the stated fraction,
normalizing it to sum to one would still be feasible strictly below the top. -/
theorem shares_le (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hy₀ : 0 ≤ y) (hy : y < envelope φ α none 1) :
    (∑ p ∈ (jet_profile φ ha ha').eligible hy, jetShare (envelope φ α) y p) ≤
      y / envelope φ α none 1 := by
  let b := envelope φ α
  have hb := jet_profile φ ha ha'
  let S := hb.eligible hy
  let r := ∑ p ∈ S, jetShare b y p
  have hr' : r < 1 := shares φ ha ha' hy
  by_contra! h
  have hg := hy₀.trans_lt hy
  have hr : 0 < r := (div_nonneg hy₀ hg.le).trans_lt h
  have hz : y / r < b none 1 := (div_lt_iff₀' hr).mpr ((div_lt_iff₀ hg).mp h)
  have hyz : y ≤ y / r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right hy₀ hr'.le)
  have hinc : S ⊆ hb.eligible hz := hb.eligible_mono hy hz hyz
  have hv (p : P1) (hp : p ∈ S) : jetShare b y p / r ≤ jetShare b (y/r) p := by
    have hs := (hb.share_bounds hy hp).1
    rcases hs.eq_or_lt with he|hs'
    · rw [← he,zero_div]
      exact (hb.share_bounds hz (hinc hp)).1
    have ht : jetShare b y p / r ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg hs hr.le,(div_le_one hr).mpr
        (single_le_sum (fun _ hq => (hb.share_bounds hy hq).1) hp)⟩
    apply ((hb.value_le_iff hz ht).mp _).2
    apply (le_div_iff₀' hr).mpr
    have hi := envelope_scale φ α p (div_pos hs' hr) hr hr'.le
    rw [mul_div_cancel₀ _ hr.ne'] at hi
    exact hi.trans (hb.isGreatest_share ((hb.mem_eligible hy).mp hp)).1.2
  have hw : 1 ≤ ∑ p ∈ hb.eligible hz, jetShare b (y/r) p := by
    calc
      1 = ∑ p ∈ S, jetShare b y p / r := by
        rw [← sum_div]
        exact (div_self hr.ne').symm
      _ ≤ ∑ p ∈ S, jetShare b (y/r) p := sum_le_sum hv
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hinc (fun _ hp _ => (hb.share_bounds hz hp).1)
  exact (shares φ ha ha' hz).not_ge hw

theorem total_length_ratio (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hy₀ : 0 ≤ y) (hy : y < envelope φ α none 1) (D : ℕ) :
    (↑(∑ p ∈ (jet_profile φ ha ha').eligible hy, allowedLength (envelope φ α) y D p) : ℝ) ≤
      y / envelope φ α none 1 * D := by
  rw [mul_comm]
  exact ((jet_profile φ ha ha').total_length_le hy D).trans
    (mul_le_mul_of_nonneg_left (shares_le φ ha ha' hy₀ hy) (Nat.cast_nonneg _))

end Block
end SpechtRankExponents
