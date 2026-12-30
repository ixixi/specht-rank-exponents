module

public import SpechtRankExponents.TruncLimit

/-! A strict decrease at the last nonzero coefficient forces a
positive excess of the degree away from the origin. -/
@[expose] public section
noncomputable section
open Finset Filter Polynomial
open scoped Classical Topology

namespace SpechtRankExponents
namespace JetEnvelope
variable {Ω : Type*} [Nonempty Ω] {b : Ω → P1 → ℝ → ℝ} {g : Ω → ℝ}
  {d j : ℕ → ℕ} {V : ℕ → (ℕ → ℂ) → ℝ} {s z : ℝ}

/-- A single point and a single threshold work simultaneously for
all low-priced combinations whose last nonzero coordinate is j n. -/
theorem strict_drop (hb : JetEnvelope b g) (hd : Tendsto d atTop atTop)
    (hV : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, VariationalError b (d n) (V n) ε)
    (hj : ∀ᶠ n in atTop, j n ≤ d n)
    (hs : Tendsto (fun n => (j n : ℝ) / d n) atTop (𝓝 s))
    (hz : z < prefixGamma b s) :
    ∃ φ : Ω, ∃ y : ℝ, z < y ∧ y < b φ (some 0) s ∧
    ∃ η : ℝ, 0 < η ∧ ∃ r : ℕ, ∀ᶠ n in atTop, ∃ k : ℕ, ∃ f : ℂ[X],
      f ≠ 0 ∧ k ≤ d n ∧ (k:ℝ) ≤ (1-η)*d n ∧ (centers k f).card ≤ r ∧
      (∀ p ∈ centers k f, b φ p ((ordAt k f p:ℝ)/d n) ≤ y) ∧
      ∀ c : ℕ → ℂ, c (j n) ≠ 0 → (∀ i, j n < i → i ≤ d n → c i = 0) → V n c ≤ z →
        Annihilates (d n) c k f ∧ ordAt k f (some 0) ≤ j n ∧
        d n - j n < k - ordAt k f (some 0) := by
  obtain ⟨φ,hφ⟩ := exists_lt_of_lt_ciSup (show z < ⨆ ψ, b ψ (some 0) s from hz)
  obtain ⟨y,hz',hy⟩ := exists_between hφ
  have hp := hd.eventually (eventually_gt_atTop 0)
  have hu : ∀ᶠ n in atTop, (j n : ℝ) / d n ∈ Set.Icc (0:ℝ) 1 :=
    (hp.and hj).mono fun _ h => nat_div_mem_unit h.1 h.2
  have hi := isClosed_Icc.mem_of_tendsto hs hu
  have ht : Tendsto (fun n => b φ (some 0) ((j n : ℝ) / d n)) atTop (𝓝 (b φ (some 0) s)) :=
    (((hb.profile φ).contin (some 0) s hi).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hs, hu⟩))
  have hy' : y < g φ := hy.trans_le (((hb.profile φ).mono _ hi ⟨zero_le_one, le_rfl⟩ hi.2).trans_eq ((hb.profile φ).top _))
  obtain ⟨η,hη,r,hr⟩ := (hb.profile φ).small_form hy' (hb.shares φ y hy')
  refine ⟨φ,y,hz',hy,η,hη,r,?_⟩
  filter_upwards [hp,hj,hV _ (sub_pos.mpr hz'),ht.eventually_const_lt hy] with n hD hJ hv ht'
  obtain ⟨k,f,hf,hk,hkl,hc,hb',ha⟩ := hr (d n) hD
  refine ⟨k,f,hf,hk,hkl,hc,hb',?_⟩
  intro c hlast htail hprice
  have hn : ∃ i ≤ d n, c i ≠ 0 := ⟨j n,hJ,hlast⟩
  have hcost : jetCost (b φ) (d n) c ≤ y := by
    have he := (abs_lt.mp (hv c hn)).1
    linarith [hb.cost_le_sup hD c φ]
  have htest := (ha c hn).mp hcost
  exact ⟨htest,(hb.profile φ).truncated_width hD hJ hlast htail hf htest hb' ht'⟩

end JetEnvelope
end SpechtRankExponents
