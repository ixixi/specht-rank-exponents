module

public import InvariantTensorRank.Specialization

@[expose] public section
noncomputable section
namespace InvariantTensorRank

open Tensor

universe u
variable {ι B : Type*} [Fintype ι] [DecidableEq ι] [Fintype B]
variable {I : ι → Type*} [∀ i, Fintype (I i)]

/-- The rows depend only on the index map and the strict threshold.
The field of the input table comes after these choices. -/
theorem rational_rows (E : Type*) [Field E] [CharZero E] [IsAlgClosed E]
    [Algebra.IsAlgebraic ℚ E] [IsGalois ℚ E] (β : (∀ i, I i) → B) {z : ℝ} (hz : 1 ≤ z) :
    ∃ (r : ℕ) (p : Fin r → B) (A : Fin r → B → ℚ), r ≤ Fintype.card B ∧
      (∀ j, asymptoticRank (A j ∘ β) ≤ Fintype.card B * z) ∧
      ∀ (K : Type u) [Field K] [CharZero K] (x : B → K), asymptoticRank (x ∘ β) < z →
        ∀ b, x b = ∑ j, x (p j) * algebraMap ℚ K (A j b) := by
  let S := {x : B → E | asymptoticRank (x ∘ β) < z}
  have hs : ∀ (σ : E ≃ₐ[ℚ] E), ∀ x ∈ S, σ ∘ x ∈ S := by
    intro σ x hx
    exact (asymptotic_extend σ.toAlgHom.toRingHom (x ∘ β)).trans_lt hx
  obtain ⟨r,p,A,hr,hA,he⟩ := fixed_rows (S := S) hs
  have hd := (Submodule.span E S).finrank_le.trans_eq (Module.finrank_pi E)
  refine ⟨r,p,A,hr.trans hd,fun j => ?_,fun K _ _ => ?_⟩
  · let L : (B → E) →ₗ[E] ((∀ i, I i) → E) :=
      { toFun := fun x => x ∘ β
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    rw [← asymptotic_algebraic (E := E)]
    have hl : ∀ x ∈ S, asymptoticRank (L x) < z := fun _ hx => hx
    have hrank := asymptotic_span (S := S) (y := algebraMap ℚ E ∘ A j) L hz hl (hA j)
    exact hrank.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity))
  · exact specialize_equation (K := K) E β p A (z := z) (fun y hy => he y (Submodule.subset_span (show y ∈ S from hy)))

namespace Tensor

variable {K : Type*} [Field K] {n : ℕ}

def positions (I : ι → Type*) (n : ℕ) :
    (∀ i, Fin n → I i) → Sym (∀ i, I i) n :=
  fun x => Word.profile fun j i => x i j

def entries (X : (∀ i, Fin n → I i) → K) : Sym (∀ i, I i) n → K :=
  fun s => X (Block.read s)

omit [Field K] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)] in
theorem invariant_table (x : Sym (∀ i, I i) n → K) :
    Invariant (x ∘ positions I n) := by
  intro σ y
  exact congrArg x (Word.profile_perm (fun j i => y i j) σ)

omit [Field K] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)] in
theorem table_entries {X : (∀ i, Fin n → I i) → K} (h : Invariant X) :
    entries X ∘ positions I n = X := by
  funext x
  obtain ⟨σ,hσ⟩ := Word.perm_of_profile (Word.profile_rep (Word.profile fun j i => x i j))
  refine Eq.trans ?_ (h σ x)
  exact congrArg X (funext fun i => funext fun j => (congrFun (congrFun hσ j) i).symm)

end Tensor
end InvariantTensorRank
