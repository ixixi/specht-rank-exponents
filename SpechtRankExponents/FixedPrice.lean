module

public import SpechtRankExponents.ThresholdTest
public import SpechtRankExponents.BlockPrices
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform price estimates in a space spanned by finitely many Taylor coefficients. -/
@[expose] public section
noncomputable section
open Finset Filter Topology Real SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents
open Block

def GridApprox (φ : Point) (b : P1 → ℝ → ℝ) (N t : ℕ) (ε : ℝ) : Prop :=
  ∀ p k, k ≤ t/2 → |headLog φ N t p k / N - b p ((k:ℝ) / (t/2 : ℕ))| < ε

def formLog (φ : Point) (N t : ℕ) (c : ℕ → ℂ) : ℝ :=
  logb 2 (φ.price N t (T N t (t/2) c))

variable {φ : Point} {N t M : ℕ} {b : P1 → ℝ → ℝ} {ε g y : ℝ} {c : ℕ → ℂ}
variable {S : Finset P1} {l : P1 → ℕ}

theorem form_one_le (φ : Point) (hN : 3*t ≤ N) (hc : ∃ i ≤ t/2, c i ≠ 0) :
    1 ≤ φ.price N t (T N t (t/2) c) := by
  have h : T N t (t/2) c ≠ 0 := by
    intro h0
    rw [← toSpecht_functional] at h0
    have he := toSpecht_injective hN (h0.trans (map_zero _).symm)
    obtain ⟨i,hi,hc⟩ := hc
    apply hc
    exact (functional_basis c (⟨i,by omega⟩ : Fin (t/2+1))).symm.trans
      (DFunLike.congr_fun he _)
  have hex : ∃ x y z, T N t (t/2) c x y z ≠ 0 := by
    by_contra! hn
    exact h (funext fun x => funext fun y => funext fun z => hn x y z)
  obtain ⟨x,y,z,hxyz⟩ := hex
  exact (φ.nonzero (f := T N t (t/2) c) hxyz).le φ.price_upper

theorem formLog_bounds (φ : Point) (hN : 3*t ≤ N) (hc : ∃ i ≤ t/2, c i ≠ 0) :
    0 ≤ formLog φ N t c ∧ formLog φ N t c ≤ N := by
  have hu := form_one_le φ hN hc
  refine ⟨logb_nonneg (by norm_num) hu,?_⟩
  apply (logb_le_iff_le_rpow (by norm_num) (zero_lt_one.trans_le hu)).mpr
  rw [rpow_natCast]
  exact (price_flag_le φ N (k := t/2) (by omega) c).trans
    (by exact_mod_cast flag_sum_bound hN (k := t/2) (by omega))

theorem formLog_le_of_span (hN : 3*t ≤ N) (hn : 0 < N)
    (hc : ∃ i ≤ t/2, c i ≠ 0)
    (hm : T N t (t/2) c ∈ Submodule.span ℂ (Set.range (spechtJets N t S l)))
    (hM : 0 < M) (hl : (∑ p ∈ S, l p) ≤ M)
    (hprice : ∀ p ∈ S, ∀ i < l p, jetLog φ N t p i / N ≤ y) :
    formLog φ N t c / N ≤ logb 2 M / N + y := by
  have hu := form_one_le φ hN hc
  have hn' : (0:ℝ) < N := by positivity
  have hB (a : Slot S l) : φ.price N t (spechtJets N t S l a) ≤ (2:ℝ) ^ (y*N) := by
    by_cases ha : 0 < φ.price N t (spechtJets N t S l a)
    · apply (logb_le_iff_le_rpow (by norm_num) ha).mp
      exact (div_le_iff₀ hn').mp (hprice a.1 a.1.2 a.2 a.2.2)
    exact (le_of_not_gt ha).trans (by positivity)
  have hp := price_le_of_mem_span _ (harmonic_price_zero φ N t) (harmonic_price_add φ)
    (harmonic_price_smul φ) hm hB
  rw [slot_card] at hp
  have hv : φ.price N t (T N t (t/2) c) ≤ M * (2:ℝ) ^ (y*N) :=
    hp.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity))
  have hx := (logb_le_logb (by norm_num : (1:ℝ) < 2) (zero_lt_one.trans_le hu)
    (by positivity)).mpr hv
  rw [logb_mul (by positivity) (by positivity),logb_rpow (by norm_num) (by norm_num)] at hx
  have := div_le_div_of_nonneg_right hx hn'.le
  rw [add_div,mul_div_cancel_right₀ _ hn'.ne'] at this
  exact this

theorem GridApprox.jet_upper (ha : GridApprox φ b N t ε) (hN : 3*t ≤ N)
    (p : P1) {i : ℕ} (hi : i ≤ t/2) :
    jetLog φ N t p i / N ≤ b p ((i:ℝ)/(t/2 : ℕ)) + ε := by
  apply (div_le_div_of_nonneg_right (jet_head φ hN p le_rfl hi) (Nat.cast_nonneg N)).trans
  linarith [(abs_lt.mp (ha p i hi)).2]

theorem GridApprox.upper (ha : GridApprox φ b N t ε) (hb : JetProfile b g)
    (hN : 3*t ≤ N) (hn : 0 < N) (hD : 0 < t/2) (hc : ∃ i ≤ t/2, c i ≠ 0) :
    formLog φ N t c / N ≤ logb 2 (t/2 : ℕ) / N + (jetCost b (t/2) c + ε) := by
  obtain ⟨k,f,hk,hf,hA,hv⟩ := (jetCost_le_iff hb hD).mp (le_refl (jetCost b (t/2) c))
  have hm := (annihilates_iff_spechtJets hN hA.1 hf hA.2.1).mp hA
  refine formLog_le_of_span hN hn hc hm hD ((sum_ordAt hA.2.1).le.trans hA.1) ?_
  intro p hp i hi
  have hl := (ordAt_le_degree hf hA.2.1 p).trans hA.1
  have hiD := hi.le.trans hl
  have hs := hb.mono p (nat_div_mem_unit hD hiD) (nat_div_mem_unit hD hl)
    (div_le_div_of_nonneg_right (by exact_mod_cast hi.le) (Nat.cast_nonneg _))
  exact (ha.jet_upper hN p hiD).trans (add_le_add_left (hs.trans (hv p hp)) _)

theorem logb_nat_small :
    Tendsto (fun n : ℕ => logb 2 n / n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  simpa only [logb,div_right_comm,zero_div] using hl.div_const (log 2)

end SpechtRankExponents
