module

public import SpechtRankExponents.FiniteCost
public import Mathlib.Topology.Semicontinuity.Basic

/-! Pointwise continuity of the profiles and simultaneous local upper
bounds on costs, before taking any finite subcover. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Filter Topology Real
namespace SpechtRankExponents.Net
open Block Binary

variable {Ω : Type*} [TopologicalSpace Ω] {Φ : Ω → Point}
  {α ε s : ℝ} {D : ℕ}

theorem profile_local (hc : Pointwise Φ) (ha : 0 < α) (ha' : α ≤ 1/3)
    (x : Ω) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ p s, s ∈ Set.Icc (0:ℝ) 1 →
      envelope (Φ y) α p s ≤ envelope (Φ x) α p s + ε := by
  obtain ⟨m,hm⟩ := local_compare hc x (Fin 2) hε
  filter_upwards [hm] with y hy
  apply Dominates.profile (m := m+1) _ ha ha'
  intro N hN X hX hn
  exact normalized_compare (zero_lt_one.trans_le (one_le_value _ hn))
    (zero_lt_one.trans_le (one_le_value _ hn)) (by omega) (hy N (by omega) X hX)

theorem profile_continuous (hc : Pointwise Φ) (ha : 0 < α) (ha' : α ≤ 1/3)
    (p : P1) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Continuous fun x => envelope (Φ x) α p s := by
  rw [continuous_iff_lower_upperSemicontinuous]
  constructor
  · intro x b hb
    obtain ⟨z,hz,hbz⟩ := exists_lt_of_lt_csSup (scores_nonempty (Φ x) α p s) hb
    rcases hz with rfl | ⟨n,d,i,t,ht,rfl⟩
    · exact Eventually.of_forall fun _ => hbz.trans_le (envelope_bounds _ _ _ _).1
    have hp : Continuous fun y => (Φ y).price n (2*d) (harmonicJet n (2*d) p i) :=
      hc (harmonicArray n (2*d) (2*d/2) (jet (2*d/2) p i))
    have hj : Continuous fun y => jetLog (Φ y) n (2*d) p i :=
      hp.logb fun y => (zero_lt_one.trans_le
        (jet_one_le (Φ y) (by have := ht.stable; omega) p (by have := ht.index; omega))).ne'
    have hs' : Continuous fun y => t * (jetLog (Φ y) n (2*d) p i - fee s d) :=
      continuous_const.mul (hj.sub continuous_const)
    filter_upwards [(hs'.continuousAt (x := x)).eventually (lt_mem_nhds hbz)] with y hy
    exact hy.trans_le (ht.score (Φ y) p)
  intro x b hb
  obtain ⟨r,hr,hr'⟩ := exists_between hb
  filter_upwards [profile_local hc ha ha' x (sub_pos.mpr hr)] with y hy
  exact (hy p s hs).trans_lt (by rwa [add_sub_cancel])

theorem cost_local (hc : Pointwise Φ) (ha : 0 < α) (ha' : α ≤ 1/3)
    (x : Ω) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ D : ℕ, 0 < D → ∀ c : ℕ → ℂ,
      jetCost (envelope (Φ y) α) D c ≤ jetCost (envelope (Φ x) α) D c + ε := by
  filter_upwards [profile_local hc ha ha' x hε] with y hy D hD c
  exact cost_compare (jet_profile (Φ y) ha ha') (jet_profile (Φ x) ha ha') hD hy c

theorem cost_upperSemicontinuous (hc : Pointwise Φ) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hD : 0 < D) (c : ℕ → ℂ) :
    UpperSemicontinuous fun x => jetCost (envelope (Φ x) α) D c := by
  intro x b hb
  obtain ⟨r,hr,hr'⟩ := exists_between hb
  filter_upwards [cost_local hc ha ha' x (sub_pos.mpr hr)] with y hy
  exact (hy D hD c).trans_lt (by rwa [add_sub_cancel])

theorem cost_attained [CompactSpace Ω] [Nonempty Ω] (hc : Pointwise Φ)
    (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) (c : ℕ → ℂ) :
    ∃ x, jetCost (envelope (Φ x) α) D c = ⨆ y, jetCost (envelope (Φ y) α) D c := by
  obtain ⟨x,_,hx⟩ := UpperSemicontinuousOn.exists_isMaxOn Set.univ_nonempty isCompact_univ
    ((cost_upperSemicontinuous hc ha ha' hD c).upperSemicontinuousOn _)
  exact ⟨x,le_antisymm
    (le_ciSup (cost_bdd Φ (fun y => jet_profile (Φ y) ha ha') hD c) x)
    (ciSup_le fun y => (isMaxOn_iff.mp hx) y (Set.mem_univ _))⟩

end SpechtRankExponents.Net
