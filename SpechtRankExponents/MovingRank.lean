module

public import SpechtRankExponents.AlgebraicCommon
public import SpechtRankExponents.MovingPoint

/-! Ordinary rank at a moving point and at a fixed transcendental point. -/
@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology

namespace SpechtRankExponents.JetEnvelope
variable {Ω : Type*} [Nonempty Ω] {b : Ω → P1 → ℝ → ℝ} {g : Ω → ℝ}
  {N t d : ℕ → ℕ} {u : ℕ → P1} {V : ℕ → (ℕ → ℂ) → ℝ}

theorem moving_limit (hb : JetEnvelope b g)
    (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop cofinite)
    (hv : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, VariationalError b (d n) (V n) e) :
    Tendsto (fun n => V n (jet (d n) (u n) 0)) atTop (𝓝 (⨆ φ, g φ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : (⨆ φ, g φ)-ε/2 < ⨆ φ, g φ := sub_lt_self _ (half_pos hε)
  obtain ⟨_,⟨φ,rfl⟩,hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty g) ht
  filter_upwards [hd.eventually (eventually_gt_atTop 0), hv (ε/2) (half_pos hε),
    (hb.profile φ).moving_lower hd hu hy] with n hn he hl
  let c := jet (d n) (u n) 0
  have hi := abs_lt.mp (he c (eval_nonzero _ (u n)))
  have ht' : (⨆ ψ, jetCost (b ψ) (d n) c) ≤ ⨆ ψ, g ψ :=
    ciSup_le fun ψ => (jetCost_le_top (hb.profile ψ) hn c).trans (le_ciSup hb.bounded ψ)
  have hl' := hl.trans_le (hb.cost_le_sup hn c φ)
  change dist (V n c) (⨆ φ, g φ) < ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

/-- The transcendental evaluation points need not move at all. -/
theorem transcendental_limit (hb : JetEnvelope b g)
    (hd : Tendsto (fun n => t n / 2) atTop atTop)
    (hu : ∀ᶠ n in atTop, ¬ IsAlgPoint (u n))
    (hv : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop,
      VariationalError b (t n/2) (Binary.rankRate (N n) (t n)) e) :
    Tendsto (fun n => Binary.rankRate (N n) (t n) (jet (t n/2) (u n) 0))
      atTop (𝓝 (⨆ φ, g φ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hb.algebraic_uniform hd hv hε,hu] with n he hp
  have hi := he _ (eval_nonzero _ (u n))
  simp only [transcendental_cost hp] at hi
  exact (Real.dist_eq _ _).trans_lt hi

end SpechtRankExponents.JetEnvelope
