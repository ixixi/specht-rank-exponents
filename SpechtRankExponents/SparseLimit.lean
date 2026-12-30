module

public import SpechtRankExponents.SparseCost
public import SpechtRankExponents.SparseLimitConsequences
public import SpechtRankExponents.TruncHarmonic

/-! The sparse noncancellation theorem for all three ranks and for
each fixed spectral point. The input is a harmonic trilinear form. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation InvariantTensorRank.Tensor Module Filter Topology Real
namespace SpechtRankExponents
open Block Binary

/-- The same basis as in the variational theorem, applied to a single
harmonic form or a linear combination. -/
def Binary.formArray {n k : ℕ} (w : CForm n k) :
    Net.Array (Fin (finrank ℂ (Harmonic n k))) :=
  let B := finBasis ℂ (Harmonic n k)
  fun a => w (B (a 0)) (B (a 1)) (B (a 2))

variable {α : ℝ}

theorem Block.sparse_approx (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) :
    SparseApprox (jetCost (envelope φ α)) (endpointProfile φ α) := by
  intro ε hε
  have he := half_pos hε
  obtain ⟨κ,hκ,h⟩ := sparse_cost (φ := φ) ha ha' he
  refine ⟨κ,hκ,?_⟩
  filter_upwards [eventually_gt_atTop 0,endpointPrice_uniform φ ha ha' he] with D hD hu c hc hw
  have h₁ := h D hD c hc hw
  have h₂ : |occupiedMax D c (endpointPrice (envelope φ α) D) -
      occupiedMax D c (fun i => endpointProfile φ α ((i:ℝ)/D))| < ε/2 :=
    occupiedMax_error hc (fun i hi => hu i (mem_coeffSupport.mp hi).1)
  rw [abs_lt] at h₁ h₂ ⊢
  constructor <;> linarith

theorem Block.sparse_price (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) :
    SparseLaw α (endpointProfile φ α) φ.price := by
  refine sparse_law_of_approx (sparse_approx φ ha ha') (endpointProfile_continuous φ ha ha')
    ?_ (fun _ _ h => h.fixed_estimate (point_limit φ α))
  intro n k hv i hi
  rw [← central_form n hi]
  exact zero_lt_one.trans_le (form_one_le φ hv ⟨i,hi,by simp [central]⟩)

namespace Net

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] {Φ : Ω → Point}

theorem sparse_approx (hc : Pointwise Φ) (hd : Duality Φ) (ha : 0 < α) (ha' : α ≤ 1/3) :
    SparseApprox (fun D c => ⨆ x, jetCost (envelope (Φ x) α) D c) (endpointSup Φ α) :=
  sparse_sup_of_fixed hc hd ha ha' (fun x => Block.sparse_approx (Φ x) ha ha')

/-- The choice of an intermediate value may depend on the form and sizes. -/
theorem sparse_intermediate (hc : Pointwise Φ) (hd : Duality Φ) (ha : 0 < α) (ha' : α ≤ 1/3)
    (r : ∀ n k : ℕ, CForm n k → ℝ) (hr : ∀ n k : ℕ, 3*k ≤ n → ∀ w : CForm n k,
      asymptoticRank (formArray w) ≤ r n k w ∧ r n k w ≤ rank (formArray w)) :
    SparseLaw α (endpointSup Φ α) r := by
  refine sparse_law_of_approx (sparse_approx hc hd ha ha') (endpointSup_continuous hc hd ha ha')
    ?_ ?_
  · intro n k hv i hi
    obtain ⟨x⟩ := hd.nonempty
    rw [← central_form n hi]
    have hu := form_one_le (Φ x) hv (c := central i) ⟨i,hi,by simp [central]⟩
    exact (zero_lt_one.trans_le hu).trans_le
      ((value_le_asymptotic (Φ x) (harmonicArray n k (k/2) (central i))).trans (hr n k hv _).1)
  intro N t hn ε hε
  filter_upwards [hn.valid,variational hc hd hn hε] with l hv hl c hne
  exact hl c hne _ (hr _ _ hv _).1 (hr _ _ hv _).2

theorem sparse_rank (hc : Pointwise Φ) (hd : Duality Φ) (ha : 0 < α) (ha' : α ≤ 1/3) :
    SparseLaw α (endpointSup Φ α) (fun _ _ w => rankOnBasis w) :=
  sparse_intermediate hc hd ha ha' _ fun _ _ _ w =>
    ⟨asymptotic_le_rank (formArray w),le_rfl⟩

theorem sparse_border (hc : Pointwise Φ) (hd : Duality Φ) (ha : 0 < α) (ha' : α ≤ 1/3) :
    SparseLaw α (endpointSup Φ α) (fun _ _ w => borderRank (formArray w)) :=
  sparse_intermediate hc hd ha ha' _ fun _ _ _ w =>
    ⟨asymptotic_le_border _,by exact_mod_cast border_le_rank (formArray w)⟩

theorem sparse_asymptotic (hc : Pointwise Φ) (hd : Duality Φ) (ha : 0 < α) (ha' : α ≤ 1/3) :
    SparseLaw α (endpointSup Φ α) (fun _ _ w => asymptoticRank (formArray w)) :=
  sparse_intermediate hc hd ha ha' _ fun _ _ _ w =>
    ⟨le_rfl,asymptotic_le_rank (formArray w)⟩

end Net
end SpechtRankExponents
