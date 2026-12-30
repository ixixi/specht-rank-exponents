module
public import SpechtRankExponents.CommonCutoff
public import SpechtRankExponents.LimitComplete

/-! Variation, the finite threshold test and common centres for the actual
limit profile. The price results use no compactness or duality hypotheses. -/
@[expose] public section
noncomputable section
open Filter Topology Real Finset SpechtRankSeparation InvariantTensorRank.Tensor
open scoped Classical
namespace SpechtRankExponents
open Block Binary

variable {α δ ε y : ℝ} {N t : ℕ → ℕ} {D : ℕ} {c : ℕ → ℂ}

namespace Block

theorem Sizes.fixed_variation (hs : Sizes α N t) (φ : Point) :
    FixedEstimate φ (envelope φ α) N t :=
  hs.fixed_estimate (point_limit φ α)

theorem fixed_near (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) (hε : 0 < ε) :
    ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n k : ℕ, m ≤ n → 3*k ≤ n →
      |(k:ℝ) / n - α| < δ → GridApprox φ (envelope φ α) n k ε ∧
      ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) →
        |formLog φ n k c / n - jetCost (envelope φ α) (k/2) c| < ε :=
  Net.fixed_near φ ha ha' (point_limit φ α) hε

theorem shares (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hy : y < envelope φ α none 1) :
    (∑ p ∈ (jet_profile φ ha ha').eligible hy, jetShare (envelope φ α) y p) < 1 :=
  shares_of_limit ha ha' (point_limit φ α) hy

theorem threshold_iff (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hy : y < envelope φ α none 1) (hD : 0 < D) (hc : ∃ i ≤ D, c i ≠ 0) :
    let S := (jet_profile φ ha ha').eligible hy
    let l := allowedLength (envelope φ α) y D
    jetCost (envelope φ α) D c ≤ y ↔ Annihilates D c (∑ p ∈ S, l p) (centerProduct S l) :=
  (jet_profile φ ha ha').threshold_iff hy (shares φ ha ha' hy) hD hc

theorem threshold_window (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hy : y < envelope φ α none 1) (hD : 0 < D) (hc : ∃ i ≤ D, c i ≠ 0) :
    let S := (jet_profile φ ha ha').eligible hy
    let l := allowedLength (envelope φ α) y D
    let a := ∑ p ∈ S, l p
    let f := centerProduct S l
    jetCost (envelope φ α) D c ≤ y ↔ ∀ j ≤ D-a, ∑ i ∈ range (a+1), f.coeff i * c (i+j) = 0 :=
  (jet_profile φ ha ha').threshold_window hy (shares φ ha ha' hy) hD hc

theorem threshold_top (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hy : envelope φ α none 1 ≤ y) (hD : 0 < D) (c : ℕ → ℂ) :
    jetCost (envelope φ α) D c ≤ y :=
  (jetCost_le_top (jet_profile φ ha ha') hD c).trans hy

theorem common (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) (hδ : 0 < δ) :
    CommonAcrossSizes α (fun n k c => formLog φ n k c / n) (envelope φ α none 1-δ) :=
  common_of_limit ha ha' (point_limit φ α) hδ

theorem Sizes.short (hs : Sizes α N t) (φ : Point) (hδ : 0 < δ)
    (c : ℕ → ℕ → ℂ) (hc : ∀ᶠ n in atTop, (∃ i ≤ t n / 2, c n i ≠ 0) ∧
      formLog φ (N n) (t n) (c n) / N n ≤ envelope φ α none 1-δ) :
    ∃ (S : Finset P1) (l : ℕ → P1 → ℕ) (η : ℝ) (f : ℕ → ℕ),
      StrictMono f ∧ 0 < η ∧ ∀ n,
        (↑(∑ p ∈ S, l n p) : ℝ) ≤ (1-η) * (↑(t (f n) / 2) : ℝ) ∧
        T (N (f n)) (t (f n)) (t (f n) / 2) (c (f n)) ∈
          Submodule.span ℂ (Set.range (spechtJets (N (f n)) (t (f n)) S (l n))) :=
  ((common φ hs.pos hs.stable hδ).along hs).short c hc

end Block

namespace Net
variable {Ω : Type*} [Nonempty Ω]

theorem rank_common (Φ : Ω → Point) (ha : 0 < α) (ha' : α ≤ 1/3) (hδ : 0 < δ) :
    CommonAcrossSizes α (fun n k c => logb 2 (rank (harmonicArray n k (k/2) c)) / n)
      ((⨆ x, envelope (Φ x) α none 1)-δ) :=
  rank_common_of_limit ha ha' (fun x => point_limit (Φ x) α) hδ

theorem border_common (Φ : Ω → Point) (ha : 0 < α) (ha' : α ≤ 1/3) (hδ : 0 < δ) :
    CommonAcrossSizes α (fun n k c => logb 2 (borderRank (harmonicArray n k (k/2) c)) / n)
      ((⨆ x, envelope (Φ x) α none 1)-δ) :=
  border_common_of_limit ha ha' (fun x => point_limit (Φ x) α) hδ

theorem asymptotic_common (Φ : Ω → Point) (ha : 0 < α) (ha' : α ≤ 1/3) (hδ : 0 < δ) :
    CommonAcrossSizes α (fun n k c => logb 2 (asymptoticRank (harmonicArray n k (k/2) c)) / n)
      ((⨆ x, envelope (Φ x) α none 1)-δ) :=
  asymptotic_common_of_limit ha ha' (fun x => point_limit (Φ x) α) hδ

end Net
end SpechtRankExponents
