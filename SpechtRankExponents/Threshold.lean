module

public import SpechtRankExponents.MinimalPolar
public import Mathlib.Topology.Order.Compact

/-! Variational costs at a fixed spectral point, including the infinite centre. -/
@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace SpechtRankExponents

/-- The limit profile at a fixed density and spectral point. -/
structure JetProfile (b : P1 → ℝ → ℝ) (g : ℝ) : Prop where
  contin : ∀ p, ContinuousOn (b p) (Set.Icc 0 1)
  mono : ∀ p, MonotoneOn (b p) (Set.Icc 0 1)
  top : ∀ p, b p 1 = g
  finite : ∀ y < g, {p | b p 0 ≤ y}.Finite

/-- All maxima over projective roots of positive-degree annihilators. -/
def jetCosts (b : P1 → ℝ → ℝ) (D : ℕ) (c : ℕ → ℂ) : Set ℝ :=
  {v | ∃ (k : ℕ) (f : ℂ[X]), 0 < k ∧ f ≠ 0 ∧ Annihilates D c k f ∧
    ∃ p ∈ centers k f, v = b p ((ordAt k f p : ℝ) / D) ∧
      ∀ q ∈ centers k f, b q ((ordAt k f q : ℝ) / D) ≤ v}

def jetCost (b : P1 → ℝ → ℝ) (D : ℕ) (c : ℕ → ℂ) : ℝ :=
  sInf (jetCosts b D c)

variable {b : P1 → ℝ → ℝ} {g y v : ℝ} {D k : ℕ} {c : ℕ → ℂ} {f : ℂ[X]}

theorem ordAt_le_degree (hf : f ≠ 0) (hfk : f.natDegree ≤ k) (p : P1) :
    ordAt k f p ≤ k := by simpa using sum_ordAt_le hf hfk {p}

theorem nat_div_mem_unit {i : ℕ} (hD : 0 < D) (hi : i ≤ D) :
    (i : ℝ) / D ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, (div_le_one (by positivity : (0:ℝ) < D)).mpr ?_⟩
  exact_mod_cast hi

theorem centers_nonempty_of_positive (hk : 0 < k) (hfk : f.natDegree ≤ k) :
    (centers k f).Nonempty := by
  by_contra he
  have := sum_ordAt hfk
  rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at this
  omega

theorem jetCosts_witness (b : P1 → ℝ → ℝ) (hk : 0 < k) (hf : f ≠ 0)
    (ha : Annihilates D c k f) :
    ∃ p ∈ centers k f, b p ((ordAt k f p : ℝ) / D) ∈ jetCosts b D c := by
  let w := fun p => b p ((ordAt k f p : ℝ) / D)
  have hn := centers_nonempty_of_positive hk ha.2.1
  obtain ⟨p, hp, he⟩ := exists_mem_eq_sup' hn w
  exact ⟨p,hp,k,f,hk,hf,ha,p,hp,rfl,fun q hq => (le_sup' w hq).trans_eq he⟩

theorem jetCosts_nonempty (b : P1 → ℝ → ℝ) (hD : 0 < D) (c : ℕ → ℂ) :
    (jetCosts b D c).Nonempty := by
  obtain ⟨f, hf, ha⟩ := exists_top_annihilator c hD
  obtain ⟨p, _, hp⟩ := jetCosts_witness b hD hf ha
  exact ⟨_, hp⟩

theorem JetProfile.cost_le_top (hb : JetProfile b g) (hv : v ∈ jetCosts b D c) :
    v ≤ g := by
  obtain ⟨k,f,hk,hf,ha,p,_,rfl,_⟩ := hv
  have hl := (ordAt_le_degree hf ha.2.1 p).trans ha.1
  exact (hb.mono p (nat_div_mem_unit (hk.trans_le ha.1) hl)
    ⟨zero_le_one,le_rfl⟩ (nat_div_mem_unit (hk.trans_le ha.1) hl).2).trans_eq (hb.top p)

/-- Below the endpoint, only finitely many distinct cost values can occur. -/
theorem JetProfile.finite_costs (hb : JetProfile b g) (D : ℕ) (c : ℕ → ℂ) (hy : y < g) :
    (jetCosts b D c ∩ Set.Iic y).Finite := by
  refine (((hb.finite y hy).prod (Set.finite_Iic D)).image
    (fun z : P1 × ℕ => b z.1 ((z.2 : ℝ) / D))).subset ?_
  rintro v ⟨⟨k,f,hk,hf,ha,p,_,rfl,_⟩,hle⟩
  have hl := (ordAt_le_degree hf ha.2.1 p).trans ha.1
  have hd := nat_div_mem_unit (hk.trans_le ha.1) hl
  exact ⟨⟨p,ordAt k f p⟩,⟨(hb.mono p ⟨le_rfl,zero_le_one⟩ hd hd.1).trans hle,hl⟩,rfl⟩

/-- If there is no cheap form, every form has cost exactly the endpoint. -/
theorem JetProfile.cost_attained (hb : JetProfile b g) (hD : 0 < D) (c : ℕ → ℂ) :
    IsLeast (jetCosts b D c) (jetCost b D c) := by
  suffices ∃ x, IsLeast (jetCosts b D c) x by
    obtain ⟨x,hx⟩ := this
    rwa [jetCost,hx.csInf_eq]
  by_cases h : ∃ x ∈ jetCosts b D c, x < g
  · obtain ⟨x,hx,hg⟩ := h
    let s := jetCosts b D c ∩ Set.Iic x
    have hne : s.Nonempty := ⟨x,hx,le_rfl⟩
    have hf : s.Finite := hb.finite_costs D c hg
    have hi := hne.csInf_mem hf
    refine ⟨sInf s,hi.1,?_⟩
    intro v hv
    rcases le_total v x with h|h
    · exact csInf_le hf.bddBelow ⟨hv,h⟩
    · exact le_trans hi.2 h
  · obtain ⟨x,hx⟩ := jetCosts_nonempty b hD c
    exact ⟨x,hx,fun v hv => (hb.cost_le_top hx).trans (not_lt.mp fun hl => h ⟨v,hv,hl⟩)⟩

theorem jetCost_le_top (hb : JetProfile b g) (hD : 0 < D) (c : ℕ → ℂ) :
    jetCost b D c ≤ g :=
  hb.cost_le_top (hb.cost_attained hD c).1

theorem jetCost_le_iff (hb : JetProfile b g) (hD : 0 < D) :
    jetCost b D c ≤ y ↔ ∃ (k : ℕ) (f : ℂ[X]),
      0 < k ∧ f ≠ 0 ∧ Annihilates D c k f ∧
      ∀ p ∈ centers k f, b p ((ordAt k f p : ℝ) / D) ≤ y := by
  have hi := hb.cost_attained hD c
  constructor
  · intro h
    obtain ⟨k,f,hk,hf,ha,_,_,_,he⟩ := hi.1
    exact ⟨k,f,hk,hf,ha,fun p hp => (he p hp).trans h⟩
  · rintro ⟨k,f,hk,hf,ha,h⟩
    obtain ⟨p,hp,he⟩ := jetCosts_witness b hk hf ha
    exact (hi.2 he).trans (h p hp)

end SpechtRankExponents
