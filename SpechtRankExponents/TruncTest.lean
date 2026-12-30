module

public import SpechtRankExponents.TruncBridge

/-! The width obstruction for the explicit common threshold
polynomial, with its centres and all lengths fixed in advance. -/
@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Topology

namespace SpechtRankExponents
namespace TruncationLaw

variable {Ω : Type*} {b : Ω → P1 → ℝ → ℝ} {g : Ω → ℝ}
  {d j : ℕ → ℕ} {V : ℕ → (ℕ → ℂ) → ℝ} {s z : ℝ}

theorem drop_test (h : TruncationLaw b g d V) (hd : Tendsto d atTop atTop)
    (hj : ∀ᶠ n in atTop, j n ≤ d n)
    (hs : Tendsto (fun n => (j n : ℝ) / d n) atTop (𝓝 s))
    (hz : z < prefixGamma b s) :
    ∃ φ : Ω, ∃ y : ℝ, z < y ∧ y < b φ (some 0) s ∧
    ∃ hy : y < g φ,
    let S := (h.profiles.profile φ).eligible hy
    (∑ p ∈ S, jetShare (b φ) y p) < 1 ∧
    (some 0 ∈ S → jetShare (b φ) y (some 0) < s) ∧
    ∀ᶠ n in atTop,
      let l := allowedLength (b φ) y (d n)
      let k := ∑ p ∈ S, l p
      let f := centerProduct S l
      (k:ℝ) ≤ d n * (∑ p ∈ S, jetShare (b φ) y p) ∧
      centers k f ⊆ S ∧ ordAt k f (some 0) ≤ j n ∧
      ∀ c : ℕ → ℂ, c (j n) ≠ 0 → (∀ i, j n < i → i ≤ d n → c i = 0) → V n c ≤ z →
        Annihilates (d n) c k f ∧ d n - j n < k - ordAt k f (some 0) := by
  obtain ⟨φ,y,hzy,hy,_,_,_,he⟩ := h.drop hj hs hz
  have hp := hd.eventually (eventually_gt_atTop 0)
  have hu : ∀ᶠ n in atTop, (j n : ℝ) / d n ∈ Set.Icc (0:ℝ) 1 :=
    (hp.and hj).mono fun _ ha => nat_div_mem_unit ha.1 ha.2
  have hi := isClosed_Icc.mem_of_tendsto hs hu
  have hb := h.profiles.profile φ
  have hy' : y < g φ := hy.trans_le (((hb.mono _ hi ⟨zero_le_one, le_rfl⟩ hi.2)
    ).trans_eq (hb.top _))
  let S := hb.eligible hy'
  have ht : Tendsto (fun n => b φ (some 0) ((j n : ℝ) / d n)) atTop (𝓝 (b φ (some 0) s)) :=
    ((hb.contin (some 0) s hi).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hs, hu⟩))
  have hl := h.profiles.shares φ y hy'
  refine ⟨φ,y,hzy,hy,hy',hl,?_,?_⟩
  · intro hm
    exact lt_of_not_ge fun hge => hy.not_ge ((hb.value_le_iff hy' hi).mpr ⟨hm,hge⟩)
  filter_upwards [hp,hj,he,ht.eventually_const_lt hy] with n hD hJ he' ht'
  let l := allowedLength (b φ) y (d n)
  let k := ∑ p ∈ S, l p
  let f := centerProduct S l
  have hf := (centerProduct_monic S l).ne_zero
  have ho : ordAt k f (some 0) ≤ j n := by
    rw [show ordAt k f (some 0) = _ from ordAt_centerProduct S l (some 0)]
    split
    · exact le_of_not_gt fun hgt => ht'.not_ge
        ((hb.value_grid_iff hy' hD hJ).mpr ⟨by assumption,hgt.le⟩)
    · exact Nat.zero_le _
  refine ⟨hb.total_length_le hy' _,centerProduct_centers_subset _ _,ho,?_⟩
  intro c hlast htail hv
  obtain ⟨k',f',hne,_,_,_,hval,ha⟩ := he'
  have htest := (ha c hlast htail hv).1
  have hn : ∃ i ≤ d n, c i ≠ 0 := ⟨j n,hJ,hlast⟩
  have hall : Annihilates (d n) c k f := htest.of_dvd
    (hb.divides_product hy' (htest.pos hne hn) hne htest hval) (hb.total_length_lt hy' hl hD).le
  exact ⟨hall,hall.last_width hf hJ hlast htail ho⟩

end TruncationLaw
end SpechtRankExponents
