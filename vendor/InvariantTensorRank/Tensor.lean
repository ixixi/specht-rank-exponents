module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Tensor

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable {I J : ι → Type*}

/-- A length-r decomposition over the ground field, allowing external coefficients. -/
def Decomposes (X : (∀ i, I i) → K) (r : ℕ) : Prop :=
  ∃ (a : Fin r → K) (u : Fin r → ∀ i, I i → K),
    ∀ x, X x = ∑ j, a j * ∏ i, u j i (x i)

omit [DecidableEq ι] in
theorem of_family (X : (∀ i, I i) → K) {T : Type*} [Fintype T] (a : T → K)
    (u : T → ∀ i, I i → K) (h : ∀ x, X x = ∑ j, a j * ∏ i, u j i (x i)) :
    Decomposes X (Fintype.card T) := by
  let e := Fintype.equivFin T
  refine ⟨fun j => a (e.symm j), fun j => u (e.symm j), fun x => ?_⟩
  rw [h]
  exact Fintype.sum_equiv e _ _ (by intro j; simp)

variable [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]

theorem coordinates (X : (∀ i, I i) → K) :
    Decomposes X (Fintype.card (∀ i, I i)) := by
  classical
  refine of_family X X (fun y i t => if t = y i then 1 else 0) fun x => ?_
  have eq_iff (y : ∀ i, I i) : (∀ i, x i = y i) ↔ x = y := funext_iff.symm
  simp [Finset.prod_boole, eq_iff]

def rank (X : (∀ i, I i) → K) : ℕ := by
  classical
  exact Nat.find (show ∃ r, Decomposes X r from ⟨_, coordinates X⟩)

theorem rank_spec (X : (∀ i, I i) → K) : Decomposes X (rank X) := by
  classical
  exact Nat.find_spec (show ∃ r, Decomposes X r from ⟨_, coordinates X⟩)

theorem rank_le {X : (∀ i, I i) → K} {r : ℕ} (h : Decomposes X r) : rank X ≤ r := by
  classical
  exact Nat.find_min' (show ∃ r, Decomposes X r from ⟨_, coordinates X⟩) h

theorem rank_le_card (X : (∀ i, I i) → K) : rank X ≤ Fintype.card (∀ i, I i) :=
  rank_le (coordinates X)

theorem rank_zero_iff (X : (∀ i, I i) → K) : rank X = 0 ↔ X = 0 := by
  constructor
  · intro h
    obtain ⟨a, u, hu⟩ := (show Decomposes X 0 from h ▸ rank_spec X)
    ext x
    simpa using hu x
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (rank_le ⟨0, 0, by simp⟩)

theorem rank_smul (X : (∀ i, I i) → K) (c : K) : rank (c • X) ≤ rank X := by
  obtain ⟨a, u, h⟩ := rank_spec X
  exact rank_le ⟨fun j => c * a j, u, fun x => by simp [h, Finset.mul_sum, mul_assoc]⟩

theorem rank_add (X Y : (∀ i, I i) → K) : rank (X + Y) ≤ rank X + rank Y := by
  obtain ⟨a, u, h⟩ := rank_spec X
  obtain ⟨b, v, g⟩ := rank_spec Y
  have H := rank_le (of_family (X + Y) (Sum.elim a b) (Sum.elim u v) (by
    intro x
    simp [Fintype.sum_sum_type, h, g]))
  simpa only [Fintype.card_sum, Fintype.card_fin] using H

def pull (X : (∀ i, I i) → K) (f : ∀ i, J i → I i) : (∀ i, J i) → K :=
  fun x => X fun i => f i (x i)

theorem rank_pull (X : (∀ i, I i) → K) (f : ∀ i, J i → I i) :
    rank (pull X f) ≤ rank X := by
  obtain ⟨a, u, h⟩ := rank_spec X
  exact rank_le ⟨a, fun j i x => u j i (f i x), fun x => h _⟩

def box (X : (∀ i, I i) → K) (Y : (∀ i, J i) → K) :
    (∀ i, I i × J i) → K :=
  fun x => X (fun i => (x i).1) * Y (fun i => (x i).2)

theorem rank_box (X : (∀ i, I i) → K) (Y : (∀ i, J i) → K) :
    rank (box X Y) ≤ rank X * rank Y := by
  obtain ⟨a, u, h⟩ := rank_spec X
  obtain ⟨b, v, g⟩ := rank_spec Y
  have H := rank_le (of_family (box X Y) (fun j : Fin (rank X) × Fin (rank Y) => a j.1 * b j.2)
    (fun j i x => u j.1 i x.1 * v j.2 i x.2) (by
      intro x
      simp only [box, h, g, Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.prod_mul_distrib]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ =>
        mul_mul_mul_comm _ _ _ _))
  simpa only [Fintype.card_prod, Fintype.card_fin] using H

def power (X : (∀ i, I i) → K) (m : ℕ) : (∀ i, Fin m → I i) → K :=
  fun x => ∏ j, X fun i => x i j

theorem rank_power (X : (∀ i, I i) → K) (m : ℕ) : rank (power X m) ≤ rank X ^ m := by
  obtain ⟨a, u, h⟩ := rank_spec X
  have H := rank_le (of_family (power X m) (fun f : Fin m → Fin (rank X) => ∏ j, a (f j))
    (fun f i x => ∏ j, u (f j) i (x j)) (by
      intro x
      simp only [power, h]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_comm (f := fun j i => u (f j) i (x i j))]))
  simpa only [Fintype.card_fun, Fintype.card_fin] using H

theorem rank_power_add (X : (∀ i, I i) → K) (m n : ℕ) :
    rank (power X (m + n)) ≤ rank (power X m) * rank (power X n) := by
  refine le_trans (le_of_eq ?_) (le_trans (rank_pull (box (power X m) (power X n))
    (J := fun i => Fin (m+n) → I i)
    (fun _ f => (fun j => f (Fin.castAdd n j), fun j => f (Fin.natAdd m j)))) (rank_box _ _))
  congr 1
  ext x
  exact Fin.prod_univ_add (fun j => X (fun i => x i j))

end Tensor
end InvariantTensorRank
