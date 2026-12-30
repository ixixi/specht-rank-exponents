module

public import SpechtRankExponents.FiniteCostCompression

/-! The selected points work at every threshold. Rank sublevels are
compared with this flag only with a positive error allowance. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation InvariantTensorRank.Tensor Finset Real
namespace SpechtRankExponents.Net
open Block Binary

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  {Φ : Ω → Point} {α ε : ℝ} {D : ℕ}

/-- One set simultaneously gives the exact value and tests it by the
explicit windows. This formulation uses the original coefficient streams. -/
theorem compressed_test [Nonempty Ω] (hc : Pointwise Φ) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hD : 0 < D) :
    ∃ (S : Finset Ω) (hS : S.Nonempty), S.card ≤ D+1 ∧
      ∀ c : ℕ → ℂ, (∃ i ≤ D, c i ≠ 0) →
        let f := fun x => jetCost (envelope (Φ x) α) D c
        (⨆ x, f x) = S.sup' hS f ∧ ∀ y : ℝ, (⨆ x, f x) ≤ y ↔
          ∀ x ∈ S, ∀ hy : y < envelope (Φ x) α none 1,
            let T := (jet_profile (Φ x) ha ha').eligible hy
            let l := allowedLength (envelope (Φ x) α) y D
            let k := ∑ p ∈ T, l p
            ∀ j ≤ D-k, ∑ i ∈ range (k+1), (centerProduct T l).coeff i * c (i+j) = 0 := by
  obtain ⟨S,hS,hcard,he⟩ := exact_compression hc ha ha' hD
  refine ⟨S,hS,hcard,?_⟩
  intro c hne f
  refine ⟨he c hne,fun y => ?_⟩
  have eq : (⨆ x, f x) = S.sup' hS f := he c hne
  rw [eq,Finset.sup'_le_iff]
  constructor
  · intro h x hx hy
    exact ((jet_profile (Φ x) ha ha').threshold_window hy
      (shares_of_limit ha ha' (point_limit (Φ x) α) hy) hD hne).mp (h x hx)
  intro h x hx
  by_cases hy : y < envelope (Φ x) α none 1
  · exact ((jet_profile (Φ x) ha ha').threshold_window hy
      (shares_of_limit ha ha' (point_limit (Φ x) α) hy) hD hne).mpr (h x hx hy)
  exact (jetCost_le_top (jet_profile (Φ x) ha ha') hD c).trans (le_of_not_gt hy)

/-- Uniform in the threshold, all coefficient streams, and every real
number between the asymptotic and ordinary ranks. -/
theorem rank_sublevel_buffer (hc : Pointwise Φ) (hd : Duality Φ) (ha : 0 < α)
    (ha' : α ≤ 1/3) (hε : 0 < ε) :
    ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n t : ℕ, m ≤ n → 3*t ≤ n →
      |(t:ℝ) / n - α| < δ → ∃ hD : 0 < t/2, ∀ c : ℕ → ℂ,
      ∀ r : ℝ, asymptoticRank (harmonicArray n t (t/2) c) ≤ r →
        r ≤ rank (harmonicArray n t (t/2) c) → ∀ y : ℝ,
        let v := fun i : Fin (t/2+1) => c i
        ((v = 0 ∨ logb 2 r / n ≤ y-ε) → v ∈ costSpace Φ ha ha' hD y) ∧
        (v ∈ costSpace Φ ha ha' hD y → v = 0 ∨ logb 2 r / n ≤ y+ε) := by
  have := hd.nonempty
  obtain ⟨m,δ,hδ,he⟩ := variational_near hc hd ha ha' hε
  obtain ⟨k,hk⟩ := exists_nat_gt (4/α)
  refine ⟨max m k,min δ (α/2),lt_min hδ (half_pos ha),?_⟩
  intro n t hn ht hnear
  obtain ⟨hm,hkn⟩ := max_le_iff.mp hn
  obtain ⟨hδ',ha''⟩ := lt_min_iff.mp hnear
  have hn' := hk.trans_le (Nat.cast_le.mpr hkn)
  have hn0 : 0 < (n : ℝ) := lt_trans (by positivity) hn'
  have ht2 : (2:ℝ) ≤ t := by
    have hb := (lt_div_iff₀ hn0).mp
      (show α/2 < (t:ℝ) / n by linarith [(abs_lt.mp ha'').1])
    linarith [(div_lt_iff₀ ha).mp hn']
  have hD : 0 < t/2 := by
    have : 2 ≤ t := by exact_mod_cast ht2
    omega
  refine ⟨hD,?_⟩
  intro c r hr hR y v
  by_cases hv : v = 0
  · simp [hv]
  have hne : ∃ i ≤ t/2, c i ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact ⟨i,Nat.le_of_lt_succ i.isLt,hi⟩
  have herr := abs_lt.mp (he n t hm ht hδ' c hne r hr hR)
  rw [mem_costSpace Φ ha ha' hD]
  simp only [or_iff_right hv]
  rw [show fullCost Φ α (t/2) v = _ from fullCost_restrict Φ α (t/2) c]
  constructor <;> intro h <;> linarith

end SpechtRankExponents.Net
