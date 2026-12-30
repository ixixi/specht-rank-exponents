module

public import SpechtRankExponents.RationalFlagDescent
public import SpechtRankExponents.RationalFlagTransport
public import SpechtRankExponents.FiniteCostBasis

/-! Rational bases for all sublevels at once. The conjugation condition
is verified for the full classical spectrum. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Module
open scoped Classical

namespace SpechtRankExponents.Net
open Block

variable {Ω : Type*} {Φ : Ω → Point} {α : ℝ} {D : ℕ}

theorem pad_conjugate (σ : ℂ ≃+* ℂ) (v : Fin (D+1) → ℂ) :
    pad (σ ∘ v) = σ ∘ pad v := by
  funext i
  simp only [pad,Function.comp_apply]
  split <;> simp

theorem fullCost_conjugate (hc : ConjugationClosed Φ) (σ : ℂ ≃+* ℂ)
    (α : ℝ) (D : ℕ) (v : Fin (D+1) → ℂ) :
    fullCost Φ α D (σ ∘ v) = fullCost Φ α D v := by
  unfold fullCost
  rw [pad_conjugate]
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := hc σ.symm x
    refine ⟨y,?_⟩
    dsimp only
    rw [hy]
    simpa only [Function.comp_def,RingEquiv.symm_apply_apply] using
      jetCost_conjugate σ.symm (Φ x) α D (σ ∘ pad v)
  · rintro ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := hc σ x
    refine ⟨y,?_⟩
    dsimp only
    rw [hy]
    exact jetCost_conjugate σ (Φ x) α D (pad v)

/-- A weak sublevel of the simultaneous cost is stable under field
automorphisms, even when individual costs are permuted. -/
theorem costSpace_conjugate [Nonempty Ω] (hc : ConjugationClosed Φ)
    (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) (y : ℝ) (σ : ℂ ≃+* ℂ)
    (v : Fin (D+1) → ℂ) (hv : v ∈ costSpace Φ ha ha' hD y) :
    σ ∘ v ∈ costSpace Φ ha ha' hD y := by
  rw [mem_costSpace,fullCost_conjugate hc]
  rcases (mem_costSpace Φ ha ha' hD).mp hv with rfl|h
  · exact Or.inl (funext fun _ => map_zero σ)
  · exact Or.inr h

theorem rational_costSpace [Nonempty Ω] (hc : ConjugationClosed Φ)
    (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) (y : ℝ) :
    costSpace Φ ha ha' hD y ≤ Submodule.span ℂ
      {w | w ∈ costSpace Φ ha ha' hD y ∧ ∀ j, ∃ q : ℚ, w j = q} :=
  rational_span _ (costSpace_conjugate hc ha ha' hD y)

/-- One rational basis works for all nonzero vectors, with nondecreasing
weights and the specified largest weight. -/
theorem rational_weighted_basis [Nonempty Ω] (hc : ConjugationClosed Φ)
    (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) :
    ∃ B : Basis (Fin (D+1)) ℂ (Fin (D+1) → ℂ),
      (∀ i j, ∃ q : ℚ, B i j = q) ∧
      Monotone (fun i => fullCost Φ α D (B i)) ∧
      fullCost Φ α D (B (Fin.last D)) = (⨆ x, envelope (Φ x) α none 1) ∧
      ∀ v, v ≠ 0 → IsGreatest {z | ∃ i, B.repr v i ≠ 0 ∧ fullCost Φ α D (B i) = z}
        (fullCost Φ α D v) :=
  weighted_basis Φ ha ha' hD (fun w => ∀ j, ∃ q : ℚ, w j = q)
    (rational_costSpace hc ha ha' hD)

/-- For the classical spectrum duality is used here only for nonemptiness. -/
theorem classical_weighted_basis (hd : Duality classicalSpectrum)
    (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) :
    ∃ B : Basis (Fin (D+1)) ℂ (Fin (D+1) → ℂ),
      (∀ i j, ∃ q : ℚ, B i j = q) ∧
      Monotone (fun i => fullCost classicalSpectrum α D (B i)) ∧
      fullCost classicalSpectrum α D (B (Fin.last D)) =
        (⨆ x, envelope (classicalSpectrum x) α none 1) ∧
      ∀ v, v ≠ 0 → IsGreatest
        {z | ∃ i, B.repr v i ≠ 0 ∧ fullCost classicalSpectrum α D (B i) = z}
        (fullCost classicalSpectrum α D v) := by
  have hn := hd.nonempty
  exact rational_weighted_basis classicalSpectrum_closed ha ha' hD

end SpechtRankExponents.Net
