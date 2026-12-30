module

public import SpechtRankExponents.TruncUniform

/-! Prefix limits, including density endpoints and full-length truncations. -/
@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Topology

namespace SpechtRankExponents
namespace JetEnvelope

variable {Ω : Type*} [Nonempty Ω] {b : Ω → P1 → ℝ → ℝ} {g : Ω → ℝ}
  {d j : ℕ → ℕ} {V : ℕ → (ℕ → ℂ) → ℝ} {s : ℝ}

/-- The finite one-sided cover controls the upper limit. A single
point suffices for the lower limit. -/
theorem gamma_tendsto (hb : JetEnvelope b g) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 s)) (hu : ∀ᶠ n in atTop, t n ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => prefixGamma b (t n)) atTop (𝓝 (prefixGamma b s)) := by
  have hs := isClosed_Icc.mem_of_tendsto ht hu
  have hφ (φ : Ω) : Tendsto (fun n => b φ (some 0) (t n)) atTop (𝓝 (b φ (some 0) s)) :=
    (((hb.profile φ).contin (some 0) s hs).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht, hu⟩))
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨φ, h⟩ := exists_lt_of_lt_ciSup (show y < ⨆ ψ, b ψ (some 0) s from hy)
    filter_upwards [hu, (hφ φ).eventually_const_lt h] with n hn hc
    exact hc.trans_le (hb.le_gamma hn φ)
  intro y hy
  let ε := (y - prefixGamma b s)/3
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨S, hS⟩ := hb.net ε he
  have hall : ∀ᶠ n in atTop, ∀ φ ∈ S, b φ (some 0) (t n) < prefixGamma b s + ε := by
    apply (eventually_all_finset S).mpr
    intro φ _
    exact (hφ φ).eventually_lt_const ((hb.le_gamma hs φ).trans_lt (lt_add_of_pos_right _ he))
  filter_upwards [hu,hall] with n hn h
  have hle : prefixGamma b (t n) ≤ prefixGamma b s + 2*ε := by
    apply ciSup_le
    intro ψ
    obtain ⟨φ,hφ',hψ⟩ := hS ψ
    linarith [h φ hφ', hψ (some 0) _ hn]
  exact hle.trans_lt (by unfold ε; linarith)

theorem next_ratio_tendsto (hd : Tendsto d atTop atTop)
    (hj : ∀ᶠ n in atTop, j n ≤ d n)
    (hs : Tendsto (fun n => (j n : ℝ) / d n) atTop (𝓝 s)) :
    Tendsto (fun n => (min (j n+1) (d n) : ℕ) / (d n : ℝ)) atTop (𝓝 s) := by
  have hu : Tendsto (fun n => (j n : ℝ) / d n + 1 / d n) atTop (𝓝 s) := by
    simpa using hs.add (tendsto_one_div_atTop_nhds_zero_nat.comp hd)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hs hu
  · filter_upwards [hj] with n h
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_min (by omega) h)) (Nat.cast_nonneg _)
  filter_upwards with n
  rw [← add_div, ← Nat.cast_succ]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (Nat.cast_nonneg _)

theorem prefix_limits (hb : JetEnvelope b g) (hd : Tendsto d atTop atTop)
    (hV : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, VariationalError b (d n) (V n) ε)
    (hj : ∀ᶠ n in atTop, j n ≤ d n)
    (hs : Tendsto (fun n => (j n : ℝ) / d n) atTop (𝓝 s)) :
    Tendsto (fun n => prefixMax (V n) (j n)) atTop (𝓝 (prefixGamma b s)) ∧
    Tendsto (fun n => sSup (prefixValues (V n) (d n) (j n))) atTop (𝓝 (prefixGamma b s)) := by
  have hp := hd.eventually (eventually_gt_atTop 0)
  have ht := hb.gamma_tendsto (next_ratio_tendsto hd hj hs)
    (hp.mono fun _ hn => nat_div_mem_unit hn (min_le_right _ _))
  have h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      dist (prefixMax (V n) (j n)) (prefixGamma b s) < ε ∧
      dist (sSup (prefixValues (V n) (d n) (j n))) (prefixGamma b s) < ε := by
    intro ε he
    filter_upwards [hp, hj, hV (ε/2) (by positivity),
      Metric.tendsto_nhds.mp ht (ε/2) (by positivity)] with n hD hJ hv hγ
    obtain ⟨h₁,h₂⟩ := hb.prefix_values_error hD hJ hv
    rw [Real.dist_eq, abs_lt] at hγ
    rw [abs_le] at h₁ h₂
    rw [Real.dist_eq, abs_lt, Real.dist_eq, abs_lt]
    constructor <;> constructor <;> linarith
  exact ⟨Metric.tendsto_nhds.mpr (fun ε he => (h ε he).mono fun _ h' => h'.1),
    Metric.tendsto_nhds.mpr (fun ε he => (h ε he).mono fun _ h' => h'.2)⟩

theorem rising_limit (hb : JetEnvelope b g) (hd : Tendsto d atTop atTop)
    (hV : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, VariationalError b (d n) (V n) ε)
    (hj : ∀ᶠ n in atTop, j n ≤ d n)
    (hs : Tendsto (fun n => (j n : ℝ) / d n) atTop (𝓝 s))
    {L u v : ℕ → ℂ}
    (ha : ∀ᶠ n in atTop,
      L n * rising (u n) (j n+1) * rising (v n) (j n) * rising (v n-u n) (j n) ≠ 0) :
    Tendsto (fun n => V n (risingSeq (L n) (u n) (v n) (j n))) atTop
      (𝓝 (prefixGamma b s)) := by
  simpa only [zero_add, sub_add_cancel] using
    (hb.trunc_same_size hd hV hj ha).add (hb.prefix_limits hd hV hj hs).1

theorem rising_full (hb : JetEnvelope b g) (hd : Tendsto d atTop atTop)
    (hV : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, VariationalError b (d n) (V n) ε)
    {L u v : ℕ → ℂ}
    (ha : ∀ᶠ n in atTop,
      L n * rising (u n) (d n+1) * rising (v n) (d n) * rising (v n-u n) (d n) ≠ 0) :
    Tendsto (fun n => V n (risingSeq (L n) (u n) (v n) (d n))) atTop
      (𝓝 (⨆ φ, g φ)) := by
  rw [← hb.gamma_one]
  apply hb.rising_limit hd hV (Eventually.of_forall fun _ => le_rfl) _ ha
  apply tendsto_const_nhds.congr'
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n h
  exact (div_self (by positivity : (d n : ℝ) ≠ 0)).symm

end JetEnvelope
end SpechtRankExponents
