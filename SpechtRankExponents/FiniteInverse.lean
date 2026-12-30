module

public import SpechtRankExponents.FiniteChoice

/-! The finite inverse theorem for arbitrary independent arrays. -/
@[expose] public section
noncomputable section
open Finset Real SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents
open MatrixTest


/-- One threshold works for all ambient arrays, spectral points and inputs.
The short annihilator is needed only if the full set of rows is too expensive. -/
theorem finite_inverse {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) {d : ℕ} (hd : 0 < d) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ m : ℕ, 0 < m → ((m*d : ℕ) : ℝ) ≤ (1-ρ)*D →
    ∀ (c : ℕ → ℂ), (∃ j ≤ D, c j ≠ 0) →
    ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
      (φ : Point) (X : Fin (d+1) → I → J → K → ℂ), LinearIndependent ℂ X →
    ∀ M : ℝ, (∀ q ≤ D-m*d, logb 2 (φ.val (monomialTest X m c q)) ≤ M) →
      let B := M / m + ⌊1/ρ⌋₊ * logb 2 (d+1)
      let L := fun p i => logb 2 (φ.val (∑ j : Fin (d+1), jet d p i j • X j))
      (∀ p, ∀ i ≤ d, L p i ≤ B) ∨
        (∃ (k : ℕ) (g : Polynomial ℂ), 0 < k ∧ k ≤ m*d ∧ g ≠ 0 ∧
          Annihilates D c k g ∧ (centers k g).card ≤ d ∧
          ∀ p ∈ centers k g, ∀ i, i*D < d*ordAt k g p → L p i ≤ B) := by
  obtain ⟨N,hN⟩ := minimal_list hρ d
  refine ⟨max N ⌈(d : ℝ)^2 / ρ⌉₊,?_⟩
  intro D hD m hm hmd c hc I J K iI iJ iK φ X hX M hM B L
  obtain ⟨hD₀,hD₁⟩ := max_le_iff.mp hD
  have hD' : (d : ℝ)^2 ≤ ρ * D := by
    rw [mul_comm,← div_le_iff₀ hρ]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hD₁)
  have hr : m*d+d ≤ D := by
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
    have h : (m*d : ℕ) + (d : ℝ) ≤ D := by nlinarith
    exact_mod_cast h
  obtain ⟨s,hcard,hs,hcover⟩ := hN D hD₀ c (m*d) hmd
  have hmem (x) (hx : x ∈ s) := (hs x).mp hx
  by_cases h : ∀ p, ∀ i ≤ d, L p i ≤ B
  · exact Or.inl h
  right
  by_contra hnone
  have hbad : ∀ x ∈ s, ∃ p i, i*D < d*ordAt x.1 x.2 p ∧ ¬ L p i ≤ B := by
    intro x hx
    obtain ⟨_,⟨hg,ha,_⟩,hk,hn⟩ := hmem x hx
    by_contra! hy
    exact hnone ⟨x.1,x.2,ha.pos hg hc,hk,hg,ha,hn,fun p _ i hi => hy p i hi⟩
  have hH : 0 < ⌊1/ρ⌋₊ := Nat.floor_pos.mpr ((le_div_iff₀ hρ).mpr (by simpa))
  have hp : ∃ p, ∃ i ≤ d, ¬ L p i ≤ B := by
    by_contra! he
    exact h he
  obtain ⟨T,hT,hbound,hT',hrows⟩ := select_rows hH (by omega : m*d ≤ D)
    (fun p i => L p i ≤ B) hp s hcard (fun x hx =>
      ⟨(hmem x hx).2.1.2.1.2.1,(hmem x hx).2.2.1⟩) hbad
  let : Nonempty T := hT.to_subtype
  let y (a : T) := localRow d a.val.1 a.val.2
  have hy : ∀ a, ∑ j, y a j • X j ≠ 0 := fun a =>
    local_nonzero hX _ (hT' a.val a.property).1
  have hv : Criterion y (probes d m D c) := by
    refine selected_criterion hρ hρ' hmd hD' hr hm s (fun x hx =>
      ⟨(hmem x hx).2.1,(hmem x hx).2.2.1⟩) (fun F => hcover _ F le_rfl)
      (fun a : T => a.val) ?_
    intro x hx
    obtain ⟨a,ha,ha'⟩ := hrows x hx
    exact ⟨⟨a,ha⟩,ha'⟩
  obtain ⟨a,ha⟩ := product_log X φ hm hy (probes_nonzero (by omega) hc) hv (M := M) (by
    rintro _ ⟨q,hq,rfl⟩ _
    rw [price_probe]
    exact hM q hq)
  rw [Fintype.card_coe,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at ha
  have hl : 0 ≤ logb 2 (d+1) := logb_nonneg (by norm_num) (by simp)
  exact (hT' a.val a.property).2
    (ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (show (T.card : ℝ) ≤ (⌊1/ρ⌋₊ : ℝ) by exact_mod_cast hbound) hl)))

end SpechtRankExponents
