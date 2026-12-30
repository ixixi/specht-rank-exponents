module

public import SpechtRankExponents.TruncEnvelope

/-! Uniform passage from variational costs to normalized logarithms.
The prefix is allowed to vary arbitrarily with the size. -/
@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Topology

namespace SpechtRankExponents
variable {Ω : Type*} {D J : ℕ} {v : (ℕ → ℂ) → ℝ} {ε : ℝ}

/-- Normalized logarithms of nonzero combinations with support in the
first J+1 coordinates. Values of coefficients past D are immaterial. -/
def prefixValues (v : (ℕ → ℂ) → ℝ) (D J : ℕ) : Set ℝ :=
  {x | ∃ c : ℕ → ℂ, (∃ i ≤ D, c i ≠ 0) ∧
    (∀ i, J < i → i ≤ D → c i = 0) ∧ x = v c}

theorem prefixMax_mem (v : (ℕ → ℂ) → ℝ) (hj : J ≤ D) :
    prefixMax v J ∈ prefixValues v D J := by
  obtain ⟨i, hi, he⟩ := exists_mem_eq_sup' (nonempty_range_iff.mpr
    (show J+1 ≠ 0 by omega)) (fun j => v (central j))
  have hi' := mem_range.mp hi
  exact ⟨central i, ⟨i, by omega, by simp [central]⟩,
    fun l hl _ => by simp [central, show l ≠ i by omega], he⟩

theorem risingSeq_nonzero (L u v : ℂ) (D J : ℕ) :
    ∃ i ≤ D, risingSeq L u v J i ≠ 0 := ⟨0, by omega, by simp [risingSeq]⟩

/-- Approximation on all nonzero coefficient lists of the given size. -/
def VariationalError (b : Ω → P1 → ℝ → ℝ) (D : ℕ) (v : (ℕ → ℂ) → ℝ) (ε : ℝ) : Prop :=
  ∀ c : ℕ → ℂ, (∃ i ≤ D, c i ≠ 0) → |v c - ⨆ φ, jetCost (b φ) D c| < ε

namespace JetEnvelope
variable [Nonempty Ω] {b : Ω → P1 → ℝ → ℝ} {g : Ω → ℝ}

/-- The finite prefix maximum is attained by a single coordinate. -/
theorem prefix_greatest (hb : JetEnvelope b g) (hD : 0 < D) (hj : J ≤ D) :
    IsGreatest (prefixValues (fun c => ⨆ φ, jetCost (b φ) D c) D J)
      (prefixGamma b ((min (J+1) D : ℕ) / (D : ℝ))) := by
  refine ⟨?_, ?_⟩
  · rw [← hb.sup_prefix_exact hD hj]
    exact prefixMax_mem _ hj
  rintro _ ⟨_, _, ht, rfl⟩
  exact hb.sup_tail_le hD hj ht

/-- A uniform error for individual inputs controls both the coordinate
maximum and the supremum over their nonzero span. -/
theorem prefix_values_error (hb : JetEnvelope b g) (hD : 0 < D) (hj : J ≤ D)
    (hv : VariationalError b D v ε) :
    let t : ℝ := (min (J+1) D : ℕ) / (D : ℝ)
    |prefixMax v J - prefixGamma b t| ≤ ε ∧
    |sSup (prefixValues v D J) - prefixGamma b t| ≤ ε := by
  intro t
  have hu : ∀ x ∈ prefixValues v D J, x ≤ prefixGamma b t + ε := by
    rintro x ⟨c, hc, ht, rfl⟩
    have h := (abs_lt.mp (hv c hc)).2
    have hc' : (⨆ φ, jetCost (b φ) D c) ≤ prefixGamma b t := hb.sup_tail_le hD hj ht
    linarith
  have hl : prefixGamma b t ≤ prefixMax v J + ε := by
    rw [show prefixGamma b t = _ from (hb.sup_prefix_exact hD hj).symm]
    apply prefixMax_le_iff.mpr
    intro i hi
    have h := (abs_lt.mp (hv (central i) ⟨i, hi.trans hj, by simp [central]⟩)).1
    have h' : v (central i) ≤ prefixMax v J :=
      (prefixMax_le_iff (v := v) (J := J)).mp le_rfl _ hi
    linarith
  have hu' := hu _ (prefixMax_mem v hj)
  have hs := le_csSup (s := prefixValues v D J) ⟨_, hu⟩ (prefixMax_mem v hj)
  have ht := csSup_le (show (prefixValues v D J).Nonempty from ⟨_, prefixMax_mem v hj⟩) hu
  rw [abs_le, abs_le]
  constructor <;> constructor <;> linarith

variable {d j : ℕ → ℕ} {V : ℕ → (ℕ → ℂ) → ℝ}

/-- The same-size error goes to zero uniformly over all truncations.
There is no convergence hypothesis on the ratio of the two indices. -/
theorem trunc_uniform (hb : JetEnvelope b g) (hd : Tendsto d atTop atTop)
    (hV : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, VariationalError b (d n) (V n) ε)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ J ≤ d n, ∀ L u v : ℂ,
      L * rising u (J+1) * rising v J * rising (v-u) J ≠ 0 →
      |V n (risingSeq L u v J) - prefixMax (V n) J| < ε := by
  have he : 0 < ε/3 := by positivity
  filter_upwards [hd.eventually (eventually_gt_atTop 0), hd.eventually (hb.rising_uniform he),
    hV _ he] with n hd' hr hv J hj L u v hadm
  have h₁ := abs_lt.mp (hv _ (risingSeq_nonzero L u v _ J))
  have h₂ := abs_lt.mp (hr J hj L u v hadm)
  have h₃ := abs_le.mp (hb.prefix_values_error hd' hj hv).1
  rw [abs_lt]
  constructor <;> linarith

theorem trunc_same_size (hb : JetEnvelope b g) (hd : Tendsto d atTop atTop)
    (hV : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, VariationalError b (d n) (V n) ε)
    (hj : ∀ᶠ n in atTop, j n ≤ d n)
    {L u v : ℕ → ℂ}
    (ha : ∀ᶠ n in atTop,
      L n * rising (u n) (j n+1) * rising (v n) (j n) * rising (v n-u n) (j n) ≠ 0) :
    Tendsto (fun n => V n (risingSeq (L n) (u n) (v n) (j n)) - prefixMax (V n) (j n))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hb.trunc_uniform hd hV hε, hj, ha] with n h hJ hA
  rw [Real.dist_eq, sub_zero]
  exact h _ hJ _ _ _ hA

end JetEnvelope
end SpechtRankExponents
