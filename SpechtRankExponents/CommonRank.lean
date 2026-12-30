module
public import SpechtRankExponents.FixedLimit
public import SpechtRankExponents.VariationalDual

/-! A fixed allocation before choosing either a sequence of sizes or an input.
The rank consequences need only a nonempty family of points. -/
@[expose] public section
noncomputable section
open Filter Topology Real Finset SpechtRankSeparation InvariantTensorRank.Tensor
open scoped Classical
namespace SpechtRankExponents
open Block Binary

def CommonAcrossSizes (α : ℝ) (A : ℕ → ℕ → (ℕ → ℂ) → ℝ) (z : ℝ) : Prop :=
  ∃ (S : Finset P1) (l : ℕ → P1 → ℕ) (η : ℝ), 0 < η ∧
    (∀ D, (↑(∑ p ∈ S, l D p) : ℝ) ≤ (1-η) * D) ∧
    ∀ {N t : ℕ → ℕ}, Sizes α N t → ∀ᶠ j in atTop, ∀ c : ℕ → ℂ,
      (∃ i ≤ t j/2, c i ≠ 0) → A (N j) (t j) c ≤ z →
      T (N j) (t j) (t j/2) c ∈
        Submodule.span ℂ (Set.range (spechtJets (N j) (t j) S (l (t j/2))))

variable {α δ z w y : ℝ} {N t : ℕ → ℕ} {φ : Point}
  {A B : ℕ → ℕ → (ℕ → ℂ) → ℝ}

theorem CommonAcrossSizes.along (h : CommonAcrossSizes α A z) (hs : Sizes α N t) :
    CommonAllocation N t (fun j => A (N j) (t j)) z := by
  obtain ⟨S,l,η,hη,hl,he⟩ := h
  exact ⟨S,l,η,hη,hl,he hs⟩

theorem CommonAcrossSizes.transfer (h : CommonAcrossSizes α A z)
    (hab : ∀ n k, 3*k ≤ n → ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) →
      A n k c ≤ B n k c) (hw : w ≤ z) : CommonAcrossSizes α B w := by
  obtain ⟨S,l,η,hη,hl,he⟩ := h
  refine ⟨S,l,η,hη,hl,?_⟩
  intro N t hs
  filter_upwards [hs.valid,he hs] with j hv h c hc ha
  exact h c hc ((hab _ _ hv c hc).trans (ha.trans hw))

theorem Block.shares_of_limit (ha : 0 < α) (ha' : α ≤ 1/3)
    (hp : ∀ p, PointLimit φ α p) (hy : y < envelope φ α none 1) :
    (∑ p ∈ (profile ha ha' hp).eligible hy, jetShare (envelope φ α) y p) < 1 := by
  obtain ⟨N,D,hs,_⟩ := canonical_sizes ha ha'
  exact (profile ha ha' hp).share_sum_lt hy hs.large (hs.valid.and hs.half_pos)
    (fun _ => hs.uniform hp)

theorem Block.common_of_limit (ha : 0 < α) (ha' : α ≤ 1/3)
    (hp : ∀ p, PointLimit φ α p) (hδ : 0 < δ) :
    CommonAcrossSizes α (fun n k c => formLog φ n k c / n)
      (envelope φ α none 1-δ) := by
  have hb := profile ha ha' hp
  let y := envelope φ α none 1-δ/2
  have hy : y < envelope φ α none 1 := sub_lt_self _ (half_pos hδ)
  have hsum := shares_of_limit ha ha' hp hy
  refine ⟨hb.eligible hy,allowedLength (envelope φ α) y,
    1-∑ p ∈ hb.eligible hy, jetShare (envelope φ α) y p,sub_pos.mpr hsum,?_,?_⟩
  · intro D
    rw [sub_sub_cancel,mul_comm]
    exact hb.total_length_le hy D
  intro N t hs
  filter_upwards [hs.valid,hs.half_pos,hs.fixed_estimate hp (δ/2) (half_pos hδ)]
    with j hv hD he c hc hz
  apply hb.threshold_span hy hsum hD hc hv
  unfold y
  linarith [(abs_lt.mp (he c hc)).1]

namespace Net
variable {Ω : Type*} [Nonempty Ω] {Φ : Ω → Point}

/-- A single choice of point followed by one allocation, even for an arbitrary
price dominating the asymptotic rank. -/
theorem common_of_dominating (ha : 0 < α) (ha' : α ≤ 1/3)
    (hp : ∀ x p, PointLimit (Φ x) α p) (hδ : 0 < δ)
    (r : ℕ → ℕ → (ℕ → ℂ) → ℝ)
    (hr : ∀ n k, 3*k ≤ n → ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) →
      asymptoticRank (harmonicArray n k (k/2) c) ≤ r n k c) :
    CommonAcrossSizes α (fun n k c => logb 2 (r n k c) / n)
      ((⨆ x, envelope (Φ x) α none 1)-δ) := by
  let g := fun x => envelope (Φ x) α none 1
  have hlt : sSup (Set.range g) - δ/3 < sSup (Set.range g) := sub_lt_self _ (by positivity)
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := exists_lt_of_lt_csSup (Set.range_nonempty g) hlt
  apply (Block.common_of_limit ha ha' (hp x) (half_pos hδ)).transfer
  · exact fun n k hv c hc => formLog_le_of_asymptotic_le (Φ x) hv hc (hr n k hv c hc)
  change sSup (Set.range g)-δ ≤ g x-δ/2
  linarith

theorem rank_common_of_limit (ha : 0 < α) (ha' : α ≤ 1/3)
    (hp : ∀ x p, PointLimit (Φ x) α p) (hδ : 0 < δ) :
    CommonAcrossSizes α (fun n k c => logb 2 (rank (harmonicArray n k (k/2) c)) / n)
      ((⨆ x, envelope (Φ x) α none 1)-δ) :=
  common_of_dominating ha ha' hp hδ (fun n k c => rank (harmonicArray n k (k/2) c))
    (fun _ _ _ _ _ => asymptotic_le_rank _)

theorem border_common_of_limit (ha : 0 < α) (ha' : α ≤ 1/3)
    (hp : ∀ x p, PointLimit (Φ x) α p) (hδ : 0 < δ) :
    CommonAcrossSizes α (fun n k c => logb 2 (borderRank (harmonicArray n k (k/2) c)) / n)
      ((⨆ x, envelope (Φ x) α none 1)-δ) :=
  common_of_dominating ha ha' hp hδ (fun n k c => borderRank (harmonicArray n k (k/2) c))
    (fun _ _ _ _ _ => asymptotic_le_border _)

theorem asymptotic_common_of_limit (ha : 0 < α) (ha' : α ≤ 1/3)
    (hp : ∀ x p, PointLimit (Φ x) α p) (hδ : 0 < δ) :
    CommonAcrossSizes α (fun n k c => logb 2 (asymptoticRank (harmonicArray n k (k/2) c)) / n)
      ((⨆ x, envelope (Φ x) α none 1)-δ) :=
  common_of_dominating ha ha' hp hδ (fun n k c => asymptoticRank (harmonicArray n k (k/2) c))
    (fun _ _ _ _ _ => le_rfl)

end Net
end SpechtRankExponents
