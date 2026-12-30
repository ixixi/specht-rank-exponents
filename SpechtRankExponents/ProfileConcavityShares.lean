module
public import SpechtRankExponents.ProfileConcavity

/-! A chord bound up to the first maximum and its effect on admissible lengths. -/
@[expose] public section
noncomputable section
open Finset SpechtRankSeparation
open scoped Classical
namespace SpechtRankExponents.Block

variable {α s y : ℝ} {p : P1}

theorem envelope_constant_of_firstTop_zero (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (h : firstTop φ α p = 0) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    envelope φ α p s = envelope φ α none 1 :=
  (firstTop_le_iff φ ha ha' p hs).mp (h.trans_le hs.1)

/-- Interpolate between the initial value and the first top value. -/
theorem envelope_chord (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (ht : 0 < firstTop φ α p) (hs : s ∈ Set.Icc 0 (firstTop φ α p)) :
    envelope φ α p 0 + s / firstTop φ α p * (envelope φ α none 1 - envelope φ α p 0)
      ≤ envelope φ α p s := by
  have h₀ : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hu := (div_le_one ht).mpr hs.2
  have h := (envelope_concave φ ha ha' p).2 h₀ (firstTop_mem φ ha ha' p)
    (sub_nonneg.mpr hu) (div_nonneg hs.1 ht.le) (sub_add_cancel _ _)
  simp only [smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ _ ht.ne',
    envelope_firstTop φ ha ha' p] at h
  exact le_trans (by apply le_of_eq; ring) h

theorem share_lt_firstTop (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hy : y < envelope φ α none 1) (hp : envelope φ α p 0 ≤ y) :
    jetShare (envelope φ α) y p < firstTop φ α p := by
  obtain ⟨hs,hb⟩ := ((jet_profile φ ha ha').isGreatest_share hp).1
  exact (envelope_lt_iff_lt_firstTop φ ha ha' p hs).mp (lt_of_le_of_lt hb hy)

/-- A centre entering at this very threshold has zero share. -/
theorem share_zero_of_initial_eq (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hy : y < envelope φ α none 1) (hp : envelope φ α p 0 = y) :
    jetShare (envelope φ α) y p = 0 := by
  obtain ⟨hs,hb⟩ := ((jet_profile φ ha ha').isGreatest_share hp.le).1
  have ht := share_lt_firstTop φ ha ha' hy hp.le
  have hv : envelope φ α p (jetShare (envelope φ α) y p) ≤ y := hb
  refine hs.1.eq_or_lt.elim Eq.symm fun hpos => ?_
  exact (hv.not_gt (hp.symm.trans_lt ((envelope_strictMonoOn φ ha ha' p)
    ⟨le_rfl,hs.1.trans ht.le⟩ ⟨hs.1,ht.le⟩ hpos))).elim

/-- Only strictly lower initial values occur in the denominator. -/
theorem weighted_share_le_firstTop (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hy : y < envelope φ α none 1) (hp : envelope φ α p 0 < y) :
    jetShare (envelope φ α) y p * (envelope φ α none 1 - envelope φ α p 0) /
      (y - envelope φ α p 0) ≤ firstTop φ α p := by
  obtain ⟨hs,hb⟩ := ((jet_profile φ ha ha').isGreatest_share hp.le).1
  have ht := share_lt_firstTop φ ha ha' hy hp.le
  have ht' := hs.1.trans_lt ht
  have hv := (envelope_chord φ ha ha' ht' ⟨hs.1,ht.le⟩).trans
    (show envelope φ α p (jetShare (envelope φ α) y p) ≤ y from hb)
  rw [div_le_iff₀ (sub_pos.mpr hp),mul_comm (firstTop φ α p)]
  rw [div_mul_eq_mul_div] at hv
  exact (div_le_iff₀ ht').mp (le_sub_iff_add_le'.mpr hv)

theorem weighted_shares (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hy : y < envelope φ α none 1) :
    (∑ p ∈ (jet_profile φ ha ha').eligible hy with envelope φ α p 0 < y,
      jetShare (envelope φ α) y p * (envelope φ α none 1 - envelope φ α p 0) /
        (y - envelope φ α p 0)) ≤ 1 :=
  (sum_le_sum (fun _ hp => weighted_share_le_firstTop φ ha ha' hy (mem_filter.mp hp).2)).trans
    (sum_firstTop_le φ ha ha' _)

end SpechtRankExponents.Block
