module

public import SpechtRankSeparation.OrbitFlag
public import SpechtRankExponents.SparseLimit
public import SpechtRankExponents.FiniteCost

/-! Coordinates of arbitrary invariant forms. We use the orbit-sum spanning
argument on the ambient permutation module before imposing the stable
size bound needed for uniqueness. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Module Finset
namespace SpechtRankExponents.Net
open Binary

variable {N t : ℕ}

theorem invariant_span (N t : ℕ) :
    Submodule.span ℂ (Set.range (invariantF N t)) = ⊤ := by
  apply top_unique
  intro f _
  have hf := OrbitFlag.invariant_le_full N t f.property
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
  refine ⟨v, Subtype.ext ?_⟩
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, invariantF] using hv

/-- No dimension hypothesis is needed. The basis includes the degree zero case. -/
def invariantBasis (hN : 3*t ≤ N) : Basis (Fin (t/2+1)) ℂ (Invariants N t) :=
  Basis.mk (flag_independent hN) (invariant_span N t).ge

theorem invariantBasis_apply (hN : 3*t ≤ N) (i : Fin (t/2+1)) :
    invariantBasis hN i = invariantF N t i :=
  Basis.mk_apply _ _ _

theorem invariant_dimension (hN : 3*t ≤ N) : finrank ℂ (Invariants N t) = t/2+1 :=
  (finrank_eq_card_basis (invariantBasis hN)).trans (Fintype.card_fin _)

/-- The unique finite list, in increasing intersection index. -/
def coefficients (hN : 3*t ≤ N) : Invariants N t ≃ₗ[ℂ] (Fin (t/2+1) → ℂ) :=
  (invariantBasis hN).equivFun

theorem list_expansion (N t : ℕ) (v : Fin (t/2+1) → ℂ) :
    T N t (t/2) (pad v) = ∑ i, v i • F N t i.val := by
  funext x y z
  simp only [T, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [pad_fin]

theorem coefficients_expand (hN : 3*t ≤ N) (f : Invariants N t) :
    T N t (t/2) (pad (coefficients hN f)) = f.val := by
  rw [list_expansion]
  have he := congrArg Subtype.val ((invariantBasis hN).sum_repr f)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, invariantBasis_apply,
    invariantF] at he
  exact he

theorem coefficients_unique (hN : 3*t ≤ N) (f : Invariants N t) (v : Fin (t/2+1) → ℂ) :
    T N t (t/2) (pad v) = f.val ↔ v = coefficients hN f := by
  obtain ⟨g, rfl⟩ := (coefficients hN).surjective v
  rw [coefficients_expand hN, (coefficients hN).injective.eq_iff, Subtype.val_inj]

theorem coefficients_nonzero (hN : 3*t ≤ N) {f : Invariants N t} (hf : f ≠ 0) :
    ∃ i ≤ t/2, pad (coefficients hN f) i ≠ 0 :=
  pad_ne fun h => hf ((coefficients hN).injective (h.trans (map_zero _).symm))

theorem coefficients_array (hN : 3*t ≤ N) (f : Invariants N t) :
    harmonicArray N t (t/2) (pad (coefficients hN f)) = formArray f.val := by
  unfold harmonicArray formArray
  rw [coefficients_expand hN]

end SpechtRankExponents.Net
