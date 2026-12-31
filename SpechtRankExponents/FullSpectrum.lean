module

public import SpechtRankExponents.SpectrumTopology
public import SpechtRankExponents.Duality.Rank
public import SpechtRankExponents.InvariantLists
public import SpechtRankExponents.Algebraic
public import SpechtRankExponents.TruncMoving
public import SpechtRankExponents.QuantitativeSharesAlgebraic
public import SpechtRankExponents.ProfileConcavityEndpoints
public import SpechtRankExponents.FiniteCostFlag
public import SpechtRankExponents.IndependentApplications

/-! Full-spectrum conclusions. Only the density, sizes, coefficients or
forms and error parameters enter these statements. The topology, duality,
and the conjugation action are all supplied by the library. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation InvariantTensorRank.Tensor Module Finset Filter Topology Real
open scoped Classical
namespace SpechtRankExponents.Net

scoped instance spectrumNonempty : Nonempty Spectrum := classicalDuality.nonempty

namespace Full
open Binary Block
variable {α ε δ s : ℝ} {N t j : ℕ → ℕ} {u : ℕ → P1} {p : P1}
  {D J : ℕ} {c : ℕ → ℂ} {z : ℂ}

/-- The maximum statement also covers the zero array. -/
theorem spectral_maximum {I : Type} [Fintype I] (X : Array I) :
    IsGreatest (Set.range fun φ : Spectrum => value φ.val X) (asymptoticRank X) := by
  refine ⟨?_, ?_⟩
  · by_cases hx : X = 0
    · subst X
      obtain ⟨φ⟩ := spectrumNonempty
      refine ⟨φ, le_antisymm (value_le_asymptotic _ _) ?_⟩
      refine (asymptotic_le_rank _).trans ?_
      rw [(rank_zero_iff (0 : Array I)).mpr rfl, Nat.cast_zero]
      exact value_nonneg φ.val (0 : Array I)
    exact classicalDuality X hx
  · rintro _ ⟨φ, rfl⟩
    exact value_le_asymptotic φ.val X

theorem one_sided (I : Type) [Fintype I] (hε : 0 < ε) :
    ∃ (S : Finset Spectrum) (M : ℕ), ∀ y : Spectrum, ∃ x ∈ S, ∀ N : ℕ, M ≤ N →
      ∀ X : Array (Fin N → I), Invariant X → X ≠ 0 →
        logb 2 (value (classicalSpectrum y) X) / N ≤ logb 2 (value (classicalSpectrum x) X) / N + ε :=
  Net.one_sided classicalPointwise I hε

theorem finite_approximation
    (ha : 0 < α) (ha' : α ≤ 1/3) (hε : 0 < ε) :
    ∃ (S : Finset Spectrum) (hS : S.Nonempty) (m : ℕ),
      (∀ D : ℕ, 0 < D → ∀ c : ℕ → ℂ,
        let f := fun x => jetCost (envelope (classicalSpectrum x) α) D c
        S.sup' hS f ≤ ⨆ x, f x ∧ (⨆ x, f x) ≤ S.sup' hS f + ε) ∧
      (∀ n k : ℕ, m ≤ n → 3*k ≤ n → ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) →
        let f := fun x => formLog (classicalSpectrum x) n k c / n
        let z := logb 2 (asymptoticRank (harmonicArray n k (k/2) c)) / n
        S.sup' hS f ≤ z ∧ z ≤ S.sup' hS f + ε) :=
  Net.finite_approximation classicalPointwise classicalDuality ha ha' hε

theorem variational (h : Sizes α N t) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      ∀ r : ℝ, asymptoticRank (harmonicArray (N l) (t l) (t l/2) c) ≤ r →
        r ≤ rank (harmonicArray (N l) (t l) (t l/2) c) →
        |logb 2 r / N l - ⨆ x : Spectrum, jetCost (envelope (classicalSpectrum x) α) (t l/2) c| < ε :=
  Net.variational classicalPointwise classicalDuality h hε

theorem variational_near
    (ha : 0 < α) (ha' : α ≤ 1/3) (hε : 0 < ε) :
    ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n k : ℕ, m ≤ n → 3*k ≤ n →
      |(k:ℝ) / n - α| < δ → ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) →
      ∀ r : ℝ, asymptoticRank (harmonicArray n k (k/2) c) ≤ r →
        r ≤ rank (harmonicArray n k (k/2) c) →
        |logb 2 r / n - ⨆ x : Spectrum, jetCost (envelope (classicalSpectrum x) α) (k/2) c| < ε :=
  Net.variational_near classicalPointwise classicalDuality ha ha' hε

/-- A uniform statement for all nonzero invariant forms, with their unique
coordinates in the intersection basis. The same threshold works for every
real value between asymptotic and ordinary rank. -/
theorem invariant_variational (h : Sizes α N t) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ hN : 3*t l ≤ N l, ∀ f : Invariants (N l) (t l), f ≠ 0 →
      ∀ r : ℝ, asymptoticRank (formArray f.val) ≤ r → r ≤ rank (formArray f.val) →
        |logb 2 r / N l - fullCost classicalSpectrum α (t l/2) (coefficients hN f)| < ε := by
  filter_upwards [variational h hε] with l hl hN f hf r hr hR
  have hv := hl _ (coefficients_nonzero hN hf)
  rw [coefficients_array hN] at hv
  exact hv r hr hR

theorem rank_variational (h : Sizes α N t)
    (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      |logb 2 (rank (harmonicArray (N l) (t l) (t l/2) c)) / N l -
        ⨆ x : Spectrum, jetCost (envelope (classicalSpectrum x) α) (t l/2) c| < ε :=
  Net.rank_variational classicalPointwise classicalDuality h hε

theorem border_variational (h : Sizes α N t)
    (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      |logb 2 (borderRank (harmonicArray (N l) (t l) (t l/2) c)) / N l -
        ⨆ x : Spectrum, jetCost (envelope (classicalSpectrum x) α) (t l/2) c| < ε :=
  Net.border_variational classicalPointwise classicalDuality h hε

theorem asymptotic_variational (h : Sizes α N t)
    (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      |logb 2 (asymptoticRank (harmonicArray (N l) (t l) (t l/2) c)) / N l -
        ⨆ x : Spectrum, jetCost (envelope (classicalSpectrum x) α) (t l/2) c| < ε :=
  Net.asymptotic_variational classicalPointwise classicalDuality h hε

theorem maximum_limit (h : Sizes α N t)
    (r : ℕ → (ℕ → ℂ) → ℝ)
    (hr : ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      asymptoticRank (harmonicArray (N l) (t l) (t l/2) c) ≤ r l c ∧
        r l c ≤ rank (harmonicArray (N l) (t l) (t l/2) c)) :
    Tendsto (fun l => sSup (normalizedValues (N l) (t l) (r l))) atTop
      (𝓝 (⨆ x : Spectrum, envelope (classicalSpectrum x) α none 1)) :=
  Net.maximum_limit classicalPointwise classicalDuality h r hr

theorem rank_maximum_limit (h : Sizes α N t) :
    let S := fun l => normalizedValues (N l) (t l)
      (fun c => rank (harmonicArray (N l) (t l) (t l/2) c))
    (∀ l, IsGreatest (S l) (sSup (S l))) ∧
      Tendsto (fun l => sSup (S l)) atTop (𝓝 (⨆ x : Spectrum, envelope (classicalSpectrum x) α none 1)) :=
  Net.rank_maximum_limit classicalPointwise classicalDuality h

theorem border_maximum_limit (h : Sizes α N t) :
    let S := fun l => normalizedValues (N l) (t l)
      (fun c => borderRank (harmonicArray (N l) (t l) (t l/2) c))
    (∀ l, IsGreatest (S l) (sSup (S l))) ∧
      Tendsto (fun l => sSup (S l)) atTop (𝓝 (⨆ x : Spectrum, envelope (classicalSpectrum x) α none 1)) :=
  Net.border_maximum_limit classicalPointwise classicalDuality h

theorem asymptotic_sup_limit (h : Sizes α N t) :
    Tendsto (fun l => sSup (normalizedValues (N l) (t l)
      (fun c => asymptoticRank (harmonicArray (N l) (t l) (t l/2) c)))) atTop
      (𝓝 (⨆ x : Spectrum, envelope (classicalSpectrum x) α none 1)) :=
  Net.asymptotic_sup_limit classicalPointwise classicalDuality h

/-! Sparse sums and single basis tensors. -/

theorem sparse_intermediate (ha : 0 < α) (ha' : α ≤ 1/3)
    (r : ∀ n k : ℕ, CForm n k → ℝ) (hr : ∀ n k : ℕ, 3*k ≤ n → ∀ w : CForm n k,
      asymptoticRank (formArray w) ≤ r n k w ∧ r n k w ≤ rank (formArray w)) :
    SparseLaw α (endpointSup classicalSpectrum α) r :=
  Net.sparse_intermediate classicalPointwise classicalDuality ha ha' r hr

theorem sparse_rank (ha : 0 < α) (ha' : α ≤ 1/3) :
    SparseLaw α (endpointSup classicalSpectrum α) (fun _ _ w => rankOnBasis w) :=
  Net.sparse_rank classicalPointwise classicalDuality ha ha'

theorem sparse_border (ha : 0 < α) (ha' : α ≤ 1/3) :
    SparseLaw α (endpointSup classicalSpectrum α) (fun _ _ w => borderRank (formArray w)) :=
  Net.sparse_border classicalPointwise classicalDuality ha ha'

theorem sparse_asymptotic (ha : 0 < α) (ha' : α ≤ 1/3) :
    SparseLaw α (endpointSup classicalSpectrum α) (fun _ _ w => asymptoticRank (formArray w)) :=
  Net.sparse_asymptotic classicalPointwise classicalDuality ha ha'

theorem endpointSup_max
    (ha : 0 < α) (ha' : α ≤ 1/3) :
    IsGreatest (endpointSup classicalSpectrum α '' Set.Icc 0 1) (⨆ x, envelope (classicalSpectrum x) α none 1) :=
  Net.endpointSup_max classicalPointwise classicalDuality ha ha'

/-! Algebraic centres and common allocations. -/

theorem algebraic_transfer (h : Sizes α N t) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t n/2, c i ≠ 0) →
      ∀ r : ℝ, asymptoticRank (harmonicArray (N n) (t n) (t n/2) c) ≤ r →
        r ≤ rank (harmonicArray (N n) (t n) (t n/2) c) →
        |logb 2 r / N n -
          ⨆ ψ, jetAlgCost (envelope (classicalSpectrum ψ) α) (envelope (classicalSpectrum ψ) α none 1) (t n/2) c| < ε :=
  Net.algebraic_transfer classicalPointwise classicalDuality h hε

theorem algebraic_near
    (ha : 0 < α) (ha' : α ≤ 1/3) (hε : 0 < ε) :
    ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n k : ℕ, m ≤ n → 3*k ≤ n →
      |(k:ℝ) / n - α| < δ → ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) →
      ∀ r : ℝ, asymptoticRank (harmonicArray n k (k/2) c) ≤ r →
        r ≤ rank (harmonicArray n k (k/2) c) →
        |logb 2 r / n -
          ⨆ ψ, jetAlgCost (envelope (classicalSpectrum ψ) α) (envelope (classicalSpectrum ψ) α none 1) (k/2) c| < ε :=
  Net.algebraic_near classicalPointwise classicalDuality ha ha' hε

theorem moving_rank (h : Sizes α N t)
    (hu : Tendsto u atTop cofinite) :
    Tendsto (fun n => rankRate (N n) (t n) (jet (t n/2) (u n) 0))
      atTop (𝓝 (⨆ ψ, envelope (classicalSpectrum ψ) α none 1)) :=
  Net.moving_rank classicalPointwise classicalDuality h hu

theorem transcendental_rank (h : Sizes α N t)
    (hu : ∀ᶠ n in atTop, ¬ IsAlgPoint (u n)) :
    Tendsto (fun n => rankRate (N n) (t n) (jet (t n/2) (u n) 0))
      atTop (𝓝 (⨆ ψ, envelope (classicalSpectrum ψ) α none 1)) :=
  Net.transcendental_rank classicalPointwise classicalDuality h hu

theorem algebraic_rank_quantitative
    (ha : 0 < α) (ha' : α ≤ 1/3)
    (hε : 0 < ε) (he : ε < δ) (hδ : δ ≤ ⨆ x, envelope (classicalSpectrum x) α none 1) :
    let g := ⨆ x, envelope (classicalSpectrum x) α none 1
    FractionalAllocation α IsAlgPoint rankRate (g-δ) ((δ-ε)/g) :=
  Net.algebraic_rank_quantitative classicalSpectrum ha ha' hε he hδ

theorem algebraic_dominating_quantitative
    (ha : 0 < α) (ha' : α ≤ 1/3)
    (hε : 0 < ε) (he : ε < δ) (hδ : δ ≤ ⨆ x, envelope (classicalSpectrum x) α none 1)
    (r : ℕ → ℕ → (ℕ → ℂ) → ℝ)
    (hr : ∀ n k, 3*k ≤ n → ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) →
      asymptoticRank (harmonicArray n k (k/2) c) ≤ r n k c) :
    let g := ⨆ x, envelope (classicalSpectrum x) α none 1
    FractionalAllocation α IsAlgPoint
      (fun n k c => logb 2 (r n k c) / n) (g-δ) ((δ-ε)/g) :=
  Net.algebraic_dominating_quantitative classicalDuality ha ha' hε he hδ r hr

theorem algebraic_asymptotic_quantitative
    (ha : 0 < α) (ha' : α ≤ 1/3)
    (hε : 0 < ε) (he : ε < δ) (hδ : δ ≤ ⨆ x, envelope (classicalSpectrum x) α none 1) :
    let g := ⨆ x, envelope (classicalSpectrum x) α none 1
    FractionalAllocation α IsAlgPoint
      (fun n k c => logb 2 (asymptoticRank (harmonicArray n k (k/2) c)) / n)
      (g-δ) ((δ-ε)/g) :=
  Net.algebraic_asymptotic_quantitative classicalDuality ha ha' hε he hδ

theorem algebraic_border_quantitative
    (ha : 0 < α) (ha' : α ≤ 1/3)
    (hε : 0 < ε) (he : ε < δ) (hδ : δ ≤ ⨆ x, envelope (classicalSpectrum x) α none 1) :
    let g := ⨆ x, envelope (classicalSpectrum x) α none 1
    FractionalAllocation α IsAlgPoint
      (fun n k c => logb 2 (borderRank (harmonicArray n k (k/2) c)) / n)
      (g-δ) ((δ-ε)/g) :=
  Net.algebraic_border_quantitative classicalDuality ha ha' hε he hδ

/-! Finite compression, rational sublevels and independent entries. -/

theorem finite_weighted_flag
    (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) :
    ∃ (S : Finset Spectrum) (hS : S.Nonempty)
      (B : Basis (Fin (D+1)) ℂ (Fin (D+1) → ℂ)) (A : Fin (D+1) → Fin (D+1) → ℚ),
      let w := fun i => fullCost classicalSpectrum α D (B i)
      S.card ≤ D+1 ∧ (∀ i j, ∃ q : ℚ, B i j = q) ∧ Monotone w ∧
      w (Fin.last D) = (⨆ x, envelope (classicalSpectrum x) α none 1) ∧
      (∀ v i, B.repr v i = ∑ j, (A i j : ℂ) * v j) ∧
      (∀ v, v ≠ 0 →
        fullCost classicalSpectrum α D v = S.sup' hS (fun x => jetCost (envelope (classicalSpectrum x) α) D (pad v)) ∧
        IsGreatest {z | ∃ i, B.repr v i ≠ 0 ∧ w i = z} (fullCost classicalSpectrum α D v)) ∧
      ∀ y, costSpace classicalSpectrum ha ha' hD y = Submodule.span ℂ (B '' {i | w i ≤ y}) ∧
        ∀ v, (v ∈ costSpace classicalSpectrum ha ha' hD y ↔ ∀ i, y < w i → ∑ j, (A i j : ℂ) * v j = 0) ∧
          (v ∈ costSpace classicalSpectrum ha ha' hD y ↔ ∀ x ∈ S, v ∈ pointSpace (classicalSpectrum x) ha ha' D y) :=
  Net.finite_weighted_flag classicalPointwise classicalSpectrum_closed ha ha' hD

theorem compressed_test (ha : 0 < α) (ha' : α ≤ 1/3)
    (hD : 0 < D) :
    ∃ (S : Finset Spectrum) (hS : S.Nonempty), S.card ≤ D+1 ∧
      ∀ c : ℕ → ℂ, (∃ i ≤ D, c i ≠ 0) →
        let f := fun x => jetCost (envelope (classicalSpectrum x) α) D c
        (⨆ x, f x) = S.sup' hS f ∧ ∀ y : ℝ, (⨆ x, f x) ≤ y ↔
          ∀ x ∈ S, ∀ hy : y < envelope (classicalSpectrum x) α none 1,
            let T := (jet_profile (classicalSpectrum x) ha ha').eligible hy
            let l := allowedLength (envelope (classicalSpectrum x) α) y D
            let k := ∑ p ∈ T, l p
            ∀ j ≤ D-k, ∑ i ∈ range (k+1), (centerProduct T l).coeff i * c (i+j) = 0 :=
  Net.compressed_test classicalPointwise ha ha' hD

theorem rank_sublevel_buffer (ha : 0 < α)
    (ha' : α ≤ 1/3) (hε : 0 < ε) :
    ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n t : ℕ, m ≤ n → 3*t ≤ n →
      |(t:ℝ) / n - α| < δ → ∃ hD : 0 < t/2, ∀ c : ℕ → ℂ,
      ∀ r : ℝ, asymptoticRank (harmonicArray n t (t/2) c) ≤ r →
        r ≤ rank (harmonicArray n t (t/2) c) → ∀ y : ℝ,
        let v := fun i : Fin (t/2+1) => c i
        ((v = 0 ∨ logb 2 r / n ≤ y-ε) → v ∈ costSpace classicalSpectrum ha ha' hD y) ∧
        (v ∈ costSpace classicalSpectrum ha ha' hD y → v = 0 ∨ logb 2 r / n ≤ y+ε) :=
  Net.rank_sublevel_buffer classicalPointwise classicalDuality ha ha' hε

theorem independent_cost
    (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D)
    (hc : independentEntries D c) (hn : ∃ i ≤ D, c i ≠ 0) :
    independentIdentity classicalSpectrum α D c :=
  Net.classical_independent_cost classicalDuality ha ha' hD hc hn

theorem independent_full_support
    (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D)
    (hc : independentEntries D c) (hn : ∀ i ≤ D, c i ≠ 0) :
    (⨆ x, jetCost (envelope (classicalSpectrum x) α) D c) = ⨆ x, envelope (classicalSpectrum x) α none 1 :=
  Net.independent_full_support classicalPointwise classicalSpectrum_closed ha ha' hD hc hn

theorem geometric_cost
    (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) (hj : J ≤ D)
    (hz : Transcendental ℚ z ∨ J < (minpoly ℚ z).natDegree) :
    (⨆ x, jetCost (envelope (classicalSpectrum x) α) D (geometricList z J)) =
      ⨆ x, envelope (classicalSpectrum x) α (some 0) ((min (J+1) D : ℕ) / (D : ℝ)) :=
  Net.geometric_cost classicalPointwise classicalSpectrum_closed ha ha' hD hj hz

theorem independent_ranks
    (h : Sizes α N t) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t n / 2, c i ≠ 0) →
      independentEntries (t n / 2) c →
      ∀ r : (ℕ → ℂ) → ℝ, (∀ d, (∃ i ≤ t n/2, d i ≠ 0) →
        asymptoticRank (harmonicArray (N n) (t n) (t n/2) d) ≤ r d ∧
          r d ≤ rank (harmonicArray (N n) (t n) (t n/2) d)) →
      |logb 2 (r c) / N n -
        occupiedMax (t n/2) c (fun i => logb 2 (r (central i)) / N n)| < ε :=
  Net.independent_ranks classicalPointwise classicalDuality classicalSpectrum_closed h hε

theorem geometric_ranks
    (h : Sizes α N t) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ J ≤ t n / 2, ∀ z : ℂ, (Transcendental ℚ z ∨ J < (minpoly ℚ z).natDegree) →
      ∀ r : ℝ, asymptoticRank (harmonicArray (N n) (t n) (t n/2) (geometricList z J)) ≤ r →
        r ≤ rank (harmonicArray (N n) (t n) (t n/2) (geometricList z J)) →
        |logb 2 r / N n -
          ⨆ x, envelope (classicalSpectrum x) α (some 0) ((min (J+1) (t n/2) : ℕ) / (↑(t n/2 : ℕ) : ℝ))| < ε :=
  Net.geometric_ranks classicalPointwise classicalDuality classicalSpectrum_closed h hε

/-! Truncated lists and the initial span. -/

theorem joint_cost_prefix_exact
    (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) (hj : J ≤ D) :
    prefixMax (fun c => ⨆ x, jetCost (envelope (classicalSpectrum x) α) D c) J =
      ⨆ x, envelope (classicalSpectrum x) α (some 0) ((min (J+1) D : ℕ) / (D : ℝ)) :=
  Block.joint_cost_prefix_exact classicalPointwise ha ha' hD hj

theorem truncation_rank (h : Sizes α N t) :
    TruncationLaw (fun x => envelope (classicalSpectrum x) α) (fun x => envelope (classicalSpectrum x) α none 1)
      (half t) (fun n c => logb 2 (rank (harmonicArray (N n) (t n) (t n/2) c)) / N n) :=
  Block.Sizes.truncation_rank h classicalPointwise classicalDuality

theorem rising_rank (h : Cut α s N t j)
    {L u v : ℕ → ℂ}
    (ha : ∀ᶠ n in atTop,
      L n * rising (u n) (j n+1) * rising (v n) (j n) * rising (v n-u n) (j n) ≠ 0) :
    Tendsto (fun n => logb 2 (rank (harmonicArray (N n) (t n) (t n/2)
      (risingSeq (L n) (u n) (v n) (j n)))) / N n)
      atTop (𝓝 (⨆ x, envelope (classicalSpectrum x) α (some 0) s)) :=
  Block.Cut.rising_rank h classicalPointwise classicalDuality ha

theorem prefix_rank (h : Sizes α N t)
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ J ≤ t n/2,
      let s := ((min (J+1) (t n/2) : ℕ) : ℝ) / (t n/2 : ℕ)
      let γ := ⨆ x, envelope (classicalSpectrum x) α (some 0) s
      let m := logb 2 ((range (J+1)).sup (fun i => rankOnBasis (F (N n) (t n) i)) : ℕ) / N n
      |m - γ| < ε ∧ |sSup (spanRankLogs (N n) (t n) J) - γ| < ε ∧
      ∀ L u v : ℂ, L * rising u (J+1) * rising v J * rising (v-u) J ≠ 0 →
        |logb 2 (rank (harmonicArray (N n) (t n) (t n/2) (risingSeq L u v J))) / N n - m| < ε :=
  Block.Sizes.moving_rank h classicalPointwise classicalDuality hε

end Full
end SpechtRankExponents.Net
