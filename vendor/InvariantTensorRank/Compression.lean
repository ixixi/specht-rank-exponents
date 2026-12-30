module

public import InvariantTensorRank.Blocks
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Tensor

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable {I : ι → Type*} [∀ i, Fintype (I i)] {m n : ℕ}

theorem rank_sum {B : Type*} (s : Finset B) (X : B → (∀ i, I i) → K) :
    rank (∑ j ∈ s, X j) ≤ ∑ j ∈ s, rank (X j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show rank (0 : (∀ i, I i) → K) = 0 from (rank_zero_iff _).mpr rfl]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (rank_add _ _).trans (Nat.add_le_add_left ih _)

theorem rank_sum_le {B : Type*} (s : Finset B) (X : B → (∀ i, I i) → K) (R : ℝ)
    (h : ∀ j ∈ s, (rank (X j) : ℝ) ≤ R) :
    (rank (∑ j ∈ s, X j) : ℝ) ≤ s.card * R := by
  have hh := Nat.cast_le (α := ℝ) |>.mpr (rank_sum s X)
  rw [Nat.cast_sum] at hh
  exact hh.trans (by simpa using Finset.sum_le_card_nsmul s _ R h)

theorem rank_span {B : Type*} [Fintype B] (L : (B → K) →ₗ[K] ((∀ i, I i) → K))
    {S : Set (B → K)} {p : B → K} (hp : p ∈ Submodule.span K S)
    {R : ℝ} (hR : 0 ≤ R) (h : ∀ q ∈ S, (rank (L q) : ℝ) ≤ R) :
    (rank (L p) : ℝ) ≤ Fintype.card B * R := by
  obtain ⟨c,hc,hs,rfl⟩ := Submodule.mem_span_set_iff_exists_finsupp_le_finrank.mp hp
  have hcard := hc.trans (Submodule.finrank_le _)
  rw [Module.finrank_pi] at hcard
  rw [Finsupp.sum, map_sum]
  refine (rank_sum_le _ _ R ?_).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hR)
  intro q hq
  rw [map_smul]
  exact (Nat.cast_le.mpr (rank_smul _ _)).trans (h q (hs hq))

/-- The sum of ranks of all coefficient tensors obtained by fixing a tail. -/
theorem rank_slices (X : (∀ i, Fin (m+n) → I i) → K) :
    rank X ≤ ∑ w : ∀ i, Fin n → I i, rank (slice X w) := by
  classical
  let Y (w : ∀ i, Fin n → I i) (x : ∀ i, Fin (m+n) → I i) : K :=
    if (fun i j => x i (Fin.natAdd m j)) = w then X x else 0
  have e : (∑ w, Y w) = X := by ext x; simp [Finset.sum_apply, Y]
  refine (congrArg rank e.symm).le.trans ((rank_sum _ _).trans (Finset.sum_le_sum ?_))
  intro w _
  obtain ⟨a, u, hu⟩ := rank_spec (slice X w)
  refine rank_le ⟨a,fun j i f => if (fun t => f (Fin.natAdd m t)) = w i then
    u j i (fun t => f (Fin.castAdd n t)) else 0, fun x => ?_⟩
  simp only [Y, Finset.prod_ite_zero, Finset.mem_univ, forall_true_left]
  by_cases hw : (fun i j => x i (Fin.natAdd m j)) = w
  · subst w
    simpa [slice, pull, Fin.append_castAdd_natAdd] using
      hu (fun i t => x i (Fin.castAdd n t))
  · have h : ¬∀ i, (fun t => x i (Fin.natAdd m t)) = w i := fun he => hw (funext he)
    simp [hw, h]

theorem card_words (I : ι → Type*) [∀ i, Fintype (I i)] (n : ℕ) :
    Fintype.card (∀ i, Fin n → I i) = Fintype.card (∀ i, I i) ^ n := by
  rw [Fintype.card_pi, Fintype.card_pi (α := I)]
  simp only [Fintype.card_fun, Fintype.card_fin, Finset.prod_pow]

theorem rank_remainder (X : (∀ i, Fin (m+n) → I i) → K) (R : ℝ)
    (h : ∀ w : ∀ i, Fin n → I i, (rank (slice X w) : ℝ) ≤ R) :
    (rank X : ℝ) ≤ (Fintype.card (∀ i, I i) : ℝ) ^ n * R := by
  have hh := Nat.cast_le (α := ℝ) |>.mpr (rank_slices X)
  rw [Nat.cast_sum] at hh
  refine hh.trans ?_
  simpa only [Finset.card_univ, card_words, nsmul_eq_mul, Nat.cast_pow] using Finset.sum_le_card_nsmul Finset.univ _ R (fun w _ => h w)

end Tensor

namespace Block

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable {I : ι → Type*} [∀ i, Fintype (I i)] {m h : ℕ}

def liftLinear (K : Type*) [Field K] (I : ι → Type*) (m h : ℕ) :
    ((Fin m → Sym (∀ i, I i) h) → K) →ₗ[K] ((∀ i, Fin m → Fin h → I i) → K) where
  toFun := lift
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem compress [∀ i, DecidableEq (I i)] {S : Set ((Fin m → Sym (∀ i, I i) h) → K)}
    {p : (Fin m → Sym (∀ i, I i) h) → K} (hp : p ∈ Submodule.span K S)
    {R : ℝ} (hR : 0 ≤ R) (hrank : ∀ q ∈ S, (Tensor.rank (lift q) : ℝ) ≤ R) :
    (Tensor.rank (lift p) : ℝ) ≤ (Fintype.card (Sym (∀ i, I i) h) : ℝ) ^ m * R := by
  have he := Tensor.rank_span (liftLinear K I m h) hp hR hrank
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at he
  exact he

end Block
end InvariantTensorRank
