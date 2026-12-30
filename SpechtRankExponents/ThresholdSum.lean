module

public import SpechtRankExponents.FixedPrice

/-! Strict inequality for the total share. -/
@[expose] public section
noncomputable section
open Finset Filter Topology Real SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents
open Block

variable {φ : Point} {N t : ℕ} {b : P1 → ℝ → ℝ} {ε g y : ℝ}

theorem GridApprox.full_bound (ha : GridApprox φ b N t ε) (hb : JetProfile b g)
    (hy : y < g) (hN : 3*t ≤ N) (hn : 0 < N) (hD : 0 < t/2)
    (hc : (hb.eligible hy).card ≤ N)
    (hs : 1 ≤ ∑ p ∈ hb.eligible hy, jetShare b y p) :
    g < 2 * (logb 2 N / N) + (y + ε) + ε := by
  let S := hb.eligible hy
  let l := fun p => allowedLength b y (t/2) p + 1
  have hl : (∑ p ∈ S, l p) ≤ N^2 := by
    calc
      _ ≤ ∑ _p ∈ S, N := sum_le_sum fun p hp => by
        have hu := hb.length_lt hy hD hp
        unfold l
        omega
      _ = S.card * N := by simp
      _ ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul_right N hc
  obtain ⟨i,hi,he⟩ := head_realized φ N t none (t/2)
  let c := jet (t/2) none i
  have hci : ∃ j ≤ t/2, c j ≠ 0 := by
    refine ⟨t/2-i,by omega,?_⟩
    simp [c,jet,Nat.add_sub_of_le hi]
  have hm := spechtJets_span (S := S) (l := l) N c (hb.cover_dimension hy (t/2) hs)
  have hprice (p : P1) (hp : p ∈ S) (i : ℕ) (hi : i < l p) :
      jetLog φ N t p i / N ≤ y + ε := by
    have hi' : i ≤ allowedLength b y (t/2) p := Nat.lt_succ_iff.mp hi
    have hiD := hi'.trans (hb.length_lt hy hD hp).le
    have he' := (hb.value_grid_iff hy hD hiD).mpr ⟨hp,hi'⟩
    exact (ha.jet_upper hN p hiD).trans (add_le_add_left he' ε)
  have hupper := formLog_le_of_span hN hn hci hm (by positivity) hl hprice
  rw [Nat.cast_pow,logb_pow,Nat.cast_ofNat,mul_div_assoc] at hupper
  change jetLog φ N t none i / N ≤ _ at hupper
  have hlower := (abs_lt.mp (ha none (t/2) le_rfl)).1
  rw [div_self (by positivity : ((t/2 : ℕ) : ℝ) ≠ 0),hb.top,he] at hlower
  linarith

/-- If the shares total at least one, taking order floor(D σ) inclusive
at every eligible centre spans the whole space. The logarithmic loss for
this many terms is at most twice log(N)/N. -/
theorem JetProfile.share_sum_lt (hb : JetProfile b g) (hy : y < g)
    {N t : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hst : ∀ᶠ n in atTop, 3*t n ≤ N n ∧ 0 < t n / 2)
    (hgrid : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, GridApprox φ b (N n) (t n) ε) :
    (∑ p ∈ hb.eligible hy, jetShare b y p) < 1 := by
  by_contra! hs
  let ε := (g-y)/4
  have hε : 0 < ε := by unfold ε; linarith
  have hlog : ∀ᶠ n in atTop, logb 2 (N n) / N n < ε :=
    (logb_nat_small.comp hN).eventually_lt_const hε
  obtain ⟨n,⟨hst',hd⟩,happ,hl,hn,hc⟩ :=
    (hst.and ((hgrid ε hε).and (hlog.and ((hN.eventually (eventually_gt_atTop 0)).and
      (hN.eventually (eventually_ge_atTop (hb.eligible hy).card)))))).exists
  have hu := happ.full_bound hb hy hst' hn hd hc hs
  unfold ε at hl hu
  linarith

end SpechtRankExponents
