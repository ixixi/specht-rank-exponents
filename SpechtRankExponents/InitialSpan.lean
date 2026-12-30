module
public import SpechtRankExponents.JetSpan

/-! Comparing the largest value on two spanning families. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SpechtRankExponents

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {x y : ℕ → V} {k : ℕ} {P : Submodule ℂ V}

def initialSpan (x : ℕ → V) (k : ℕ) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range (fun i : Fin (k+1) => x i))

theorem initialSpan_le_iff : initialSpan x k ≤ P ↔ ∀ i ≤ k, x i ∈ P := by
  rw [initialSpan,Submodule.span_le]
  constructor
  · intro h i hi
    exact h ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
  · rintro h _ ⟨i,rfl⟩
    exact h i (Nat.lt_succ_iff.mp i.isLt)

theorem mem_initialSpan (x : ℕ → V) {i : ℕ} (hi : i ≤ k) :
    x i ∈ initialSpan x k :=
  initialSpan_le_iff.mp le_rfl i hi

/-- A triangular coefficient matrix with nonzero diagonal preserves every
initial span, even when the original family is linearly dependent. -/
theorem initialSpan_triangular (A : ℕ → ℕ → ℂ)
    (hd : ∀ i ≤ k, A i i ≠ 0)
    (hy : ∀ i ≤ k, y i = ∑ j ∈ range (i+1), A i j • x j) :
    initialSpan y k = initialSpan x k := by
  apply le_antisymm
  · apply initialSpan_le_iff.mpr
    intro i hi
    rw [hy i hi]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (mem_initialSpan x ((Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hi))
  · apply initialSpan_le_iff.mpr
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have hl : (∑ j ∈ range i, A i j • x j) ∈ initialSpan y k := by
        apply Submodule.sum_mem
        intro j hj
        exact Submodule.smul_mem _ _ (ih j (mem_range.mp hj) ((mem_range.mp hj).le.trans hi))
      apply ((initialSpan y k).smul_mem_iff (hd i hi)).mp
      have hm := (initialSpan y k).sub_mem (mem_initialSpan y hi) hl
      rw [hy i hi,sum_range_succ,add_sub_cancel_left] at hm
      exact hm

/-- Largest price among the terms of orders 0 through k. -/
def initialPrice (φ : V → ℝ) (x : ℕ → V) (k : ℕ) : ℝ :=
  univ.sup' univ_nonempty (fun i : Fin (k+1) => φ (x i))

omit [AddCommGroup V] [Module ℂ V] in
theorem price_le_initialPrice (φ : V → ℝ) (x : ℕ → V) {i : ℕ} (hi : i ≤ k) :
    φ (x i) ≤ initialPrice φ x k :=
  Finset.le_sup' (fun i : Fin (k+1) => φ (x i)) (mem_univ ⟨i, Nat.lt_succ_of_le hi⟩)

omit [AddCommGroup V] [Module ℂ V] in
theorem initialPrice_le_iff (φ : V → ℝ) {B : ℝ} :
    initialPrice φ x k ≤ B ↔ ∀ i ≤ k, φ (x i) ≤ B := by
  constructor
  · intro h i hi
    exact (price_le_initialPrice φ x hi).trans h
  · intro h
    exact Finset.sup'_le _ _ (fun i _ => h _ (Nat.lt_succ_iff.mp i.isLt))

/-- Price of any linear combination, with no independence requirement. -/
theorem price_le_of_mem_span {ι : Type*} [Fintype ι] (φ : V → ℝ) (hz : φ 0 = 0)
    (ha : ∀ u v, φ (u+v) ≤ φ u + φ v)
    (hs : ∀ (c : ℂ) u, φ (c • u) ≤ φ u) {v : ι → V} {u : V}
    (hu : u ∈ Submodule.span ℂ (Set.range v)) {B : ℝ} (hB : ∀ i, φ (v i) ≤ B) :
    φ u ≤ Fintype.card ι * B := by
  obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
  have bound (s : Finset ι) : φ (∑ i ∈ s, a i • v i) ≤ ∑ _i ∈ s, B := by
    induction s using Finset.induction_on with
    | empty => simp [hz]
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi]
      exact (ha _ _).trans (add_le_add ((hs _ _).trans (hB i)) ih)
  simpa only [sum_const,nsmul_eq_mul,card_univ] using bound univ

theorem initialPrice_compare (φ : V → ℝ) (hz : φ 0 = 0)
    (ha : ∀ u v, φ (u+v) ≤ φ u + φ v)
    (hs : ∀ (c : ℂ) u, φ (c • u) ≤ φ u) (hle : initialSpan x k ≤ initialSpan y k) :
    initialPrice φ x k ≤ (k+1 : ℕ) * initialPrice φ y k := by
  apply (initialPrice_le_iff φ).mpr
  intro i hi
  have hu : x i ∈ Submodule.span ℂ (Set.range (fun j : Fin (k+1) => y j)) :=
    initialSpan_le_iff.mp hle i hi
  simpa only [Fintype.card_fin] using
    price_le_of_mem_span φ hz ha hs hu (fun j => price_le_initialPrice φ y (Nat.lt_succ_iff.mp j.isLt))

end SpechtRankExponents
