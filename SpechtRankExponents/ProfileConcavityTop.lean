module
public import SpechtRankExponents.FixedConclusions

/-! The first time each profile reaches its common maximum. -/
@[expose] public section
noncomputable section
open Finset SpechtRankSeparation
open scoped Classical
namespace SpechtRankExponents.Block

variable {α s : ℝ}

def firstTop (φ : Point) (α : ℝ) (p : P1) : ℝ :=
  sInf (Set.Icc (0:ℝ) 1 ∩ envelope φ α p ⁻¹' {envelope φ α none 1})

theorem firstTop_isLeast (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) (p : P1) :
    IsLeast (Set.Icc (0:ℝ) 1 ∩ envelope φ α p ⁻¹' {envelope φ α none 1})
      (firstTop φ α p) := by
  have hb := jet_profile φ ha ha'
  have hc : IsCompact (Set.Icc (0:ℝ) 1 ∩ envelope φ α p ⁻¹' {envelope φ α none 1}) :=
    isCompact_Icc.of_isClosed_subset
      ((hb.contin p).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      Set.inter_subset_left
  exact hc.isLeast_sInf ⟨1,⟨zero_le_one,le_rfl⟩,hb.top p⟩

theorem firstTop_mem (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) (p : P1) :
    firstTop φ α p ∈ Set.Icc (0:ℝ) 1 :=
  (firstTop_isLeast φ ha ha' p).1.1

theorem envelope_firstTop (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) (p : P1) :
    envelope φ α p (firstTop φ α p) = envelope φ α none 1 :=
  (firstTop_isLeast φ ha ha' p).1.2

theorem firstTop_le_iff (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) (p : P1)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    firstTop φ α p ≤ s ↔ envelope φ α p s = envelope φ α none 1 := by
  have hb := jet_profile φ ha ha'
  refine ⟨fun h => le_antisymm ?_ ?_,fun he => (firstTop_isLeast φ ha ha' p).2 ⟨hs,he⟩⟩
  · exact (hb.mono p hs ⟨zero_le_one,le_rfl⟩ hs.2).trans_eq (hb.top p)
  · exact (envelope_firstTop φ ha ha' p).symm.trans_le
      (hb.mono p (firstTop_mem φ ha ha' p) hs h)

theorem envelope_lt_iff_lt_firstTop (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) (p : P1)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    envelope φ α p s < envelope φ α none 1 ↔ s < firstTop φ α p := by
  have hb := jet_profile φ ha ha'
  have hu := (hb.mono p hs ⟨zero_le_one,le_rfl⟩ hs.2).trans_eq (hb.top p)
  rw [lt_iff_le_and_ne, and_iff_right hu, ne_eq, ← firstTop_le_iff φ ha ha' p hs, not_le]

/-- If the sum exceeded one, rescaling the positive first times to have
sum one would leave every corresponding profile strictly below the top. -/
theorem sum_firstTop_le (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) (S : Finset P1) :
    ∑ p ∈ S, firstTop φ α p ≤ 1 := by
  let τ := firstTop φ α
  let T := S.filter (fun p => τ p ≠ 0)
  let z := ∑ p ∈ T, τ p
  have hz : z = ∑ p ∈ S, firstTop φ α p := sum_filter_ne_zero S
  rw [← hz]
  by_contra! hgt
  have hpos : 0 < z := zero_lt_one.trans hgt
  have hT : T.Nonempty := by
    by_contra he
    exact hpos.ne (by simp [z,not_nonempty_iff_eq_empty.mp he])
  have hu (p : P1) (hp : p ∈ T) : τ p / z ∈ Set.Icc (0:ℝ) 1 ∧ τ p / z < τ p := by
    have ht := firstTop_mem φ ha ha' p
    have ht' : 0 < τ p := ht.1.lt_of_ne (Ne.symm (mem_filter.mp hp).2)
    have hlt := div_lt_self ht' hgt
    exact ⟨⟨div_nonneg ht'.le hpos.le,hlt.le.trans ht.2⟩,hlt⟩
  obtain ⟨q,hq,hmax⟩ := T.exists_max_image (fun p => envelope φ α p (τ p / z)) hT
  let y := envelope φ α q (τ q / z)
  have hy : y < envelope φ α none 1 :=
    (envelope_lt_iff_lt_firstTop φ ha ha' q (hu q hq).1).mpr (hu q hq).2
  have hb := jet_profile φ ha ha'
  have hv (p : P1) (hp : p ∈ T) :
      p ∈ hb.eligible hy ∧ τ p / z ≤ jetShare (envelope φ α) y p :=
    (hb.value_le_iff hy (hu p hp).1).mp (hmax p hp)
  apply (shares φ ha ha' hy).not_ge
  calc
    1 = ∑ p ∈ T, τ p / z := by rw [← sum_div]; exact (div_self hpos.ne').symm
    _ ≤ ∑ p ∈ T, jetShare (envelope φ α) y p := sum_le_sum fun p hp => (hv p hp).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun p hp => (hv p hp).1)
      (fun _ hp _ => (hb.share_bounds hy hp).1)

end SpechtRankExponents.Block
