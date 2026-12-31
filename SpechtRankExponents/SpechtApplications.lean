module

public import SpechtRankExponents.FullSpectrum
public import SpechtRankSeparation.Polytabloid

/-! Statements on the span of the two-row polytabloids. The harmonic model
is used only in the proofs. Both the forms and the chosen arrays live on
the specified subspace of the permutation module. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation InvariantTensorRank.Tensor Module Finset Filter Topology Real
namespace SpechtRankExponents.Net.Full
open Binary Block TwoRow

variable {n k : ℕ} {α ε : ℝ} {N t : ℕ → ℕ}

abbrev RowSpace (n : ℕ) := Submodule ℂ (Finset (Fin n) → ℂ)
abbrev RowForm (W : RowSpace n) := W → W → W → ℂ

/-- Trilinearity and invariance under simultaneous permutations. -/
def IsInvariant (W : RowSpace n) (f : RowForm W) : Prop :=
  (∀ g : W ≃ₗ[ℂ] W, (∃ σ : Equiv.Perm (Fin n), ∀ x : W, ∀ s : Finset (Fin n),
    (g x).val (s.map σ.toEmbedding) = x.val s) →
    ∀ x y z, f (g x) (g y) (g z) = f x y z) ∧
  (∀ (a : ℂ) x x' y z, f (a • x + x') y z = a * f x y z + f x' y z) ∧
  (∀ (a : ℂ) x y y' z, f x (a • y + y') z = a * f x y z + f x y' z) ∧
  (∀ (a : ℂ) x y z z', f x y (a • z + z') = a * f x y z + f x y z')

def intersection (W : RowSpace n) (k i : ℕ) : RowForm W := fun x y z =>
  ∑ Z ∈ univ.powersetCard (k-2*i),
    ∑ A ∈ Zᶜ.powersetCard i,
      ∑ B ∈ (Z ∪ A)ᶜ.powersetCard i,
        ∑ C ∈ (Z ∪ A ∪ B)ᶜ.powersetCard i,
          x.val (Z ∪ A ∪ B) * y.val (Z ∪ B ∪ C) * z.val (Z ∪ C ∪ A)

def rowArray (W : RowSpace n) (f : RowForm W) : Array (Fin (finrank ℂ W)) :=
  let B := finBasis ℂ W
  fun a => f (B (a 0)) (B (a 1)) (B (a 2))

/-- The expansion exists and is unique even at k = 0. -/
theorem specht_expansion (hn : 3*k ≤ n) :
    ∀ f : RowForm (specht n k), IsInvariant (specht n k) f →
      ∃! v : Fin (k/2+1) → ℂ, f = ∑ i, v i • intersection (specht n k) k i.val := by
  rw [specht_eq (show 2*k ≤ n by omega)]
  intro f hf
  let F : Invariants n k := ⟨f, hf⟩
  refine ⟨coefficients hn F, ?_, ?_⟩
  · exact ((list_expansion n k _).symm.trans (coefficients_expand hn F)).symm
  intro v hv
  exact (coefficients_unique hn F v).mp ((list_expansion n k v).trans hv.symm)

/-- All choices of intermediate rank use the same coefficient list.
The size cutoff is uniform over forms. -/
theorem specht_variational (h : Sizes α N t) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ f : RowForm (specht (N l) (t l)),
      IsInvariant (specht (N l) (t l)) f → f ≠ 0 →
      ∃ v : Fin (t l/2+1) → ℂ,
        f = ∑ i, v i • intersection (specht (N l) (t l)) (t l) i.val ∧
        v ≠ 0 ∧ ∀ r : ℝ, asymptoticRank (rowArray (specht (N l) (t l)) f) ≤ r →
          r ≤ rank (rowArray (specht (N l) (t l)) f) →
          |logb 2 r / N l - fullCost classicalSpectrum α (t l/2) v| < ε := by
  filter_upwards [h.valid, invariant_variational h hε] with l hl he
  rw [specht_eq (show 2*t l ≤ N l by omega)]
  intro f hf hn
  let F : Invariants (N l) (t l) := ⟨f, hf⟩
  have hF : F ≠ 0 := fun hz => hn (congrArg Subtype.val hz)
  exact ⟨coefficients hl F, ((list_expansion _ _ _).symm.trans (coefficients_expand hl F)).symm,
    fun hz => hF ((coefficients hl).injective (hz.trans (map_zero _).symm)), he hl F hF⟩

/-- Any rank between the two extremes is permitted. This includes ordinary,
border and asymptotic rank. The support bound is chosen before the forms. -/
theorem specht_sparse (h : Sizes α N t) {w : ℕ → ℕ}
    (hw : Tendsto (fun D => (w D : ℝ)/D) atTop (𝓝 0)) (hε : 0 < ε)
    (R : ∀ {I : Type} [Fintype I], Array I → ℝ)
    (hR : ∀ {I : Type} [Fintype I] (X : Array I), asymptoticRank X ≤ R X ∧ R X ≤ rank X) :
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
  have ha := sparse_intermediate h.pos h.stable (fun _ _ f => R (formArray f))
    (fun _ _ _ f => hR (formArray f))
  filter_upwards [h.valid, ha.uniform_by_degree h hw hε] with l hl he
  rw [specht_eq (show 2*t l ≤ N l by omega)]
  intro v hv hcard
  have hs := he (pad v) (pad_ne hv) hcard
  unfold SparseFormulas at hs
  rw [list_expansion] at hs
  exact hs

end SpechtRankExponents.Net.Full
