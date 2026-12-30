module

public import SpechtRankExponents.FiniteNormalize

/-! Selected local rows satisfy the valuation criterion simultaneously. -/
@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace SpechtRankExponents.MatrixTest

variable {A : Type} [Fintype A] [Nonempty A] {d m D : ℕ} {c : ℕ → ℂ}

def probes (d m D : ℕ) (c : ℕ → ℂ) : Set (Packet (Alphabet d) (Fin m)) :=
  {b | ∃ q ≤ D-m*d, b = probe d m c q}

/-- The selected rows do not depend on the valuation. If the list is
empty, the strict case for the normalized measurement is impossible. -/
theorem selected_criterion {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hmd : ((m*d : ℕ) : ℝ) ≤ (1-ρ)*D) (hD : (d : ℝ)^2 ≤ ρ*D)
    (hr : m*d+d ≤ D) (hm : 0 < m)
    (s : Finset (ℕ × ℂ[X]))
    (hs : ∀ x ∈ s, MinimalAnnihilator D c x.1 x.2 ∧ x.1 ≤ m*d)
    (hcover : ∀ F : ℂ[X], F ≠ 0 → Annihilates D c (m*d) F →
      (centers (m*d) F).card ≤ d → ∃ x ∈ s, FormDvd x.1 x.2 (m*d) F)
    (a : A → P1 × ℕ)
    (ha : ∀ x ∈ s, ∃ l, (a l).2 * D < d*ordAt x.1 x.2 (a l).1) :
    Criterion (fun l => localRow d (a l).1 (a l).2) (probes d m D c) := by
  intro Γ inst v hv
  have hc := bounded_complex v hv
  obtain ⟨f,t,hf,hn,hu,hrow,htest⟩ := normalized_test v hv a m c
  let w (q : ℕ) := v (valMeasurement (m*d) (f^m) c q)
  obtain ⟨q,hq,hmax⟩ := (range (D-m*d+1)).exists_max_image w ⟨0,by simp⟩
  obtain ⟨r,hv'⟩ := htest q
  have hl : ∃ l, v (valJet d f (a l).1 (a l).2)^m ≤ w q := by
    rcases lt_or_ge (w q) 1 with hb | hb
    · obtain ⟨x,hx,hb'⟩ := valuation_inverse v hc s hs hcover hr hm hf hn hu hb
        (fun j hj => hmax j (mem_range.mpr (Nat.lt_succ_of_le hj))) hρ hρ' hmd hD
      obtain ⟨l,hl⟩ := ha x hx
      exact ⟨l,hb' _ _ hl⟩
    · obtain ⟨l⟩ := ‹Nonempty A›
      exact ⟨l,(pow_le_one₀ zero_le (valJet_nonneg v hc hn _ _ _)).trans hb⟩
  obtain ⟨l,hl⟩ := hl
  refine ⟨l,_,⟨q,by simpa using hq,rfl⟩,r,fun j => ?_⟩
  refine (pow_le_pow_left₀ zero_le (hrow l j) m).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right hl zero_le).trans hv'

/-- Every exponent between zero and the degree of the power occurs. -/
theorem word_sum {j : ℕ} (hj : j ≤ m*d) :
    ∃ u : Fin m → Alphabet d, (∑ i, (u i).val) = j := by
  induction m generalizing j with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    exact ⟨Fin.elim0,by simp [hj0]⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hj
    obtain ⟨u,hu⟩ := ih (j := j-d) (by omega)
    refine ⟨Fin.cons (α := fun _ => Alphabet d) ⟨min j d,by omega⟩ u,?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,hu]
    omega

theorem probes_nonzero (hmd : m*d ≤ D) (hc : ∃ j ≤ D, c j ≠ 0) :
    ∃ z ∈ probes d m D c, z ≠ 0 := by
  obtain ⟨j,hj,hc⟩ := hc
  obtain ⟨u,hu⟩ := word_sum (min_le_right j (m*d))
  refine ⟨probe d m c (j-m*d),⟨j-m*d,by omega,rfl⟩,fun h => ?_⟩
  have he := congrFun h u
  simp only [probe,hu,show min j (m*d) + (j-m*d) = j by omega,Pi.zero_apply] at he
  exact hc he

end SpechtRankExponents.MatrixTest
