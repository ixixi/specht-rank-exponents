module

public import SpechtRankExponents.AlgebraicCost
public import SpechtRankExponents.HalfDegree
public import SpechtRankExponents.TruncUniform

/-! Evaluation at a moving projective point and the middle coefficient. -/
@[expose] public section
noncomputable section
open Polynomial Finset Filter
open scoped Classical Topology

namespace SpechtRankExponents

variable {D k : ℕ} {p : P1} {f : ℂ[X]} {b : P1 → ℝ → ℝ} {g : ℝ}

/-- The lower of the two middle indices works in odd degree as well. -/
theorem middle_sharp (hk : k ≤ D) :
    (∃ f : ℂ[X], f ≠ 0 ∧ Annihilates D (central (D/2)) k f) ↔ D < 2*k := by
  refine ⟨?_, exists_annihilator_of_half_lt _ hk⟩
  rintro ⟨f,hf,ha⟩
  by_contra! h
  apply hf
  exact central_obstruction (n := D/2) (k := k) (by omega)
    ⟨by omega, ha.2.1, fun q hq => ha.2.2 _ (hq.trans (by omega))⟩

theorem eval_nonzero (D : ℕ) (p : P1) : ∃ i ≤ D, jet D p 0 i ≠ 0 := by
  cases p with
  | none => exact ⟨D, le_rfl, by simp [jet]⟩
  | some z => exact ⟨0, Nat.zero_le _, by simp [jet]⟩

/-- Test with the constant chart polynomial at a finite point, and with
the highest power at infinity. -/
theorem eval_mem_centers (hf : f ≠ 0) (ha : Annihilates D (jet D p 0) k f) :
    p ∈ centers k f := by
  rw [mem_centers hf]
  cases p with
  | some z =>
    apply (jet_vanish_iff hf ha.2.1 (some z) 1).mp
    intro i hi
    have h := ha.2.2 1 (by simp)
    rwa [show i = 0 by omega, pair_jet_finite, ← pair_jet_finite z D, ← mul_one f]
  | none =>
    rw [ordAt]
    have h := ha.2.2 (X^(D-k)) (by rw [natDegree_X_pow])
    have hk := ha.1
    have hl := ha.2.1
    by_contra! he
    rw [pair_jet_infty (Nat.zero_le _), Nat.sub_zero, coeff_mul_X_pow',
      ite_eq_left (by omega), Nat.sub_sub_self hk, show k = f.natDegree by omega,
      coeff_natDegree] at h
    exact leadingCoeff_ne_zero.mpr hf h

theorem JetProfile.eval_cost_lower (hb : JetProfile b g) (hD : 0 < D) (p : P1) :
    b p 0 ≤ jetCost b D (jet D p 0) := by
  obtain ⟨k,f,_,hf,ha,_,_,_,hmax⟩ := (hb.cost_attained hD (jet D p 0)).1
  have hu := nat_div_mem_unit hD ((ordAt_le_degree hf ha.2.1 p).trans ha.1)
  exact (hb.mono p ⟨le_rfl,zero_le_one⟩ hu hu.1).trans (hmax p (eval_mem_centers hf ha))

theorem transcendental_cost (hp : ¬ IsAlgPoint p) (b : P1 → ℝ → ℝ) (g : ℝ) (D : ℕ) :
    jetAlgCost b g D (jet D p 0) = g := by
  apply jetAlgCost_empty
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨_,_,_,hf,ha,halg,_⟩
  exact hp (halg _ (eval_mem_centers hf ha))

variable {d : ℕ → ℕ} {u : ℕ → P1} {V : ℕ → (ℕ → ℂ) → ℝ}

theorem JetProfile.moving_lower (hb : JetProfile b g)
    (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop cofinite)
    {y : ℝ} (hy : y < g) :
    ∀ᶠ n in atTop, y < jetCost b (d n) (jet (d n) (u n) 0) := by
  filter_upwards [hd.eventually (eventually_gt_atTop 0),
    hu.eventually (show ∀ᶠ p in cofinite, y < b p 0 by
      rw [Filter.Eventually,mem_cofinite]
      exact (hb.finite y hy).subset fun p h => by simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] using h)] with n hn hp
  exact hp.trans_le (hb.eval_cost_lower hn _)

theorem JetProfile.moving_limit (hb : JetProfile b g)
    (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop cofinite)
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ c : ℕ → ℂ,
      (∃ i ≤ d n, c i ≠ 0) → |V n c - jetCost b (d n) c| < ε) :
    Tendsto (fun n => V n (jet (d n) (u n) 0)) atTop (𝓝 g) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hd.eventually (eventually_gt_atTop 0), hv (ε/2) (half_pos hε),
    hb.moving_lower hd hu (sub_lt_self g (half_pos hε))] with n hn he hl
  have hi := abs_lt.mp (he _ (eval_nonzero _ (u n)))
  have ht := jetCost_le_top hb hn (jet (d n) (u n) 0)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end SpechtRankExponents
