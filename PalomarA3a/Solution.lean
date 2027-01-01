module

public import SpechtRankExponents.SpechtApplications

/-! Full-spectrum proofs on the two-row Specht space. -/

@[expose] public noncomputable section

open Finset Module Filter Topology Real

namespace PalomarA3a
open SpechtRankSeparation.TwoRow InvariantTensorRank.Tensor
open SpechtRankExponents SpechtRankExponents.Block SpechtRankExponents.Net
open SpechtRankExponents.Net.Full

variable {n k D : ℕ} {α ε : ℝ} {N t : ℕ → ℕ}

/-- The maximum spectral value equals the asymptotic rank, even for zero arrays. -/
theorem spectral_maximum {I : Type} [Fintype I] (X : SpechtRankExponents.Net.Array I) :
    IsGreatest (Set.range fun φ : Spectrum => value φ.val X) (asymptoticRank X) := by
  exact SpechtRankExponents.Net.Full.spectral_maximum X

/-- Every invariant trilinear form has a unique intersection expansion, including at k = 0. -/
theorem specht_expansion (hn : 3*k ≤ n) :
    ∀ f : RowForm (specht n k), IsInvariant (specht n k) f →
      ∃! v : Fin (k/2+1) → ℂ, f = ∑ i, v i • intersection (specht n k) k i.val := by
  exact SpechtRankExponents.Net.Full.specht_expansion hn

/-- Theorem 16.2. One size threshold works for all nonzero invariant forms
and all ranks between the asymptotic and ordinary ranks. -/
theorem specht_variational (h : Sizes α N t) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ f : RowForm (specht (N l) (t l)),
      IsInvariant (specht (N l) (t l)) f → f ≠ 0 →
      ∃ v : Fin (t l/2+1) → ℂ,
        f = ∑ i, v i • intersection (specht (N l) (t l)) (t l) i.val ∧
        v ≠ 0 ∧ ∀ r : ℝ, asymptoticRank (rowArray (specht (N l) (t l)) f) ≤ r →
          r ≤ InvariantTensorRank.Tensor.rank (rowArray (specht (N l) (t l)) f) →
          |logb 2 r / N l - fullCost classicalSpectrum α (t l/2) v| < ε := by
  exact SpechtRankExponents.Net.Full.specht_variational h hε

/-- Theorem 18.4. For sublinear support the normalized log rank approaches
both the largest occupied endpoint exponent and the largest occupied log rank
on the same scale. The support bound is fixed before the coefficients. -/
theorem specht_sparse (h : Sizes α N t) {w : ℕ → ℕ}
    (hw : Tendsto (fun D => (w D : ℝ)/D) atTop (𝓝 0)) (hε : 0 < ε)
    (R : ∀ {I : Type} [Fintype I], SpechtRankExponents.Net.Array I → ℝ)
    (hR : ∀ {I : Type} [Fintype I] (X : SpechtRankExponents.Net.Array I), asymptoticRank X ≤ R X ∧ R X ≤ InvariantTensorRank.Tensor.rank X) :
    ∀ᶠ l in atTop, ∀ v : Fin (t l/2+1) → ℂ, v ≠ 0 →
      (coeffSupport (t l/2) (pad v)).card ≤ w (t l/2) →
        let W := specht (N l) (t l)
        let F := intersection W (t l)
        let f := ∑ i, v i • F i.val
        let a := logb 2 (R (rowArray W f)) / N l
        |a - occupiedMax (t l/2) (pad v)
          (fun i => endpointSup classicalSpectrum α ((i:ℝ)/(t l/2:ℕ)))| < ε ∧
        |a - logb 2 (occupiedMax (t l/2) (pad v)
          (fun i => R (rowArray W (F i)))) / N l| < ε := by
  exact SpechtRankExponents.Net.Full.specht_sparse h hw hε R hR

/-- Theorem 20.1. At fixed density and degree, at most D+1 points suffice
simultaneously for all nonzero vectors. The same cost is the largest active
weight in a single rational basis with a rational coordinate map. -/
theorem common_spectrum_and_basis
    (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) :
    ∃ (S : Finset Spectrum) (hS : S.Nonempty)
      (B : Basis (Fin (D+1)) ℂ (Fin (D+1) → ℂ)) (A : Fin (D+1) → Fin (D+1) → ℚ),
      let w := fun i => fullCost classicalSpectrum α D (B i)
      S.card ≤ D+1 ∧ (∀ i j, ∃ q : ℚ, B i j = q) ∧ Monotone w ∧
      w (Fin.last D) = (⨆ x, envelope (classicalSpectrum x) α none 1) ∧
      (∀ v i, B.repr v i = ∑ j, (A i j : ℂ) * v j) ∧
      (∀ v, v ≠ 0 →
        fullCost classicalSpectrum α D v = S.sup' hS (fun x => jetCost (envelope (classicalSpectrum x) α) D (pad v)) ∧
        IsGreatest {z | ∃ i, B.repr v i ≠ 0 ∧ w i = z} (fullCost classicalSpectrum α D v)) := by
  obtain ⟨S,hS,B,A,hcard,hB,hw,hg,hA,hv,_⟩ :=
    SpechtRankExponents.Net.Full.finite_weighted_flag ha ha' hD
  exact ⟨S,hS,B,A,hcard,hB,hw,hg,hA,hv⟩

end PalomarA3a
