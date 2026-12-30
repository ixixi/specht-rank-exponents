module

public import SpechtRankExponents.MatrixWords
public import SpechtRankSeparation.Spectral
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Prices of word tensors inside a fixed rectangular tensor space. -/
@[expose] public section
noncomputable section
open Finset SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents.MatrixTest

variable {I J K I' J' K' W L M A : Type}
  [Fintype I] [Fintype J] [Fintype K] [Fintype I'] [Fintype J'] [Fintype K']
  [Fintype W] [Fintype L] [Fintype M] [Fintype A]

theorem reindex_val (φ : Point) (f : I → J → K → ℂ)
    (a : I' ≃ I) (b : J' ≃ J) (c : K' ≃ K) :
    φ.val (fun i j k => f (a i) (b j) (c k)) = φ.val f := by
  apply le_antisymm (φ.restrict f a b c)
  simpa using φ.restrict (fun i j k => f (a i) (b j) (c k)) a.symm b.symm c.symm

theorem prod_val_fin (φ : Point) {n : ℕ} (f : Fin n → I → J → K → ℂ) :
    φ.val (fun (x : Fin n → I) (y : Fin n → J) (z : Fin n → K) =>
      ∏ i, f i (x i) (y i) (z i)) = ∏ i, φ.val (f i) := by
  induction n with
  | zero =>
    have h := reindex_val φ (fun _ _ _ : Unit => (1:ℂ))
      (Equiv.ofUnique (Fin 0 → I) Unit)
      (Equiv.ofUnique (Fin 0 → J) Unit)
      (Equiv.ofUnique (Fin 0 → K) Unit)
    simpa [Point.unit] using h
  | succ n ih =>
    rw [← reindex_val φ _ (Fin.consEquiv (fun _ : Fin (n+1) => I))
      (Fin.consEquiv (fun _ : Fin (n+1) => J)) (Fin.consEquiv (fun _ : Fin (n+1) => K)),
      Fin.prod_univ_succ,← ih (fun i => f i.succ),← φ.tensor]
    congr 1
    funext x y z
    simp [Fin.prod_univ_succ,Fin.consEquiv_apply]

theorem prod_val (φ : Point) (f : A → I → J → K → ℂ) :
    φ.val (fun (x : A → I) (y : A → J) (z : A → K) =>
      ∏ i, f i (x i) (y i) (z i)) = ∏ i, φ.val (f i) := by
  let e := Fintype.equivFin A
  rw [← reindex_val φ _ (Equiv.arrowCongr e.symm (Equiv.refl I))
    (Equiv.arrowCongr e.symm (Equiv.refl J)) (Equiv.arrowCongr e.symm (Equiv.refl K)),
    ← Equiv.prod_comp e.symm (fun i => φ.val (f i)),← prod_val_fin φ (fun i => f (e.symm i))]
  congr 1
  funext x y z
  change ∏ i, f i (x (e i)) (y (e i)) (z (e i)) = _
  simpa only [Equiv.symm_apply_apply] using Equiv.prod_comp e (fun i => f (e.symm i) (x i) (y i) (z i))

variable (X : W → I → J → K → ℂ)

/-- Group like legs after expansion in the specified family `X`. -/
def evalArray : Packet W L →ₗ[ℂ] ((L → I) → (L → J) → (L → K) → ℂ) where
  toFun u x y z := test (RingHom.id ℂ) (fun i w => X w (x i) (y i) (z i)) u
  map_add' u v := by
    funext x y z
    simp [test,add_mul,sum_add_distrib]
  map_smul' a u := by
    funext x y z
    simp [test,mul_sum,mul_assoc]

omit [Fintype I] [Fintype J] [Fintype K] in
theorem evalArray_apply (u : Packet W L) (x : L → I) (y : L → J) (z : L → K) :
    evalArray X u x y z = ∑ w, u w * ∏ i, X (w i) (x i) (y i) (z i) := rfl

variable (φ : Point)

def price (u : Packet W L) := φ.val (evalArray X u)

theorem price_reorder (e : L ≃ M) (u : Packet W L) :
    price X φ (reorder e u) = price X φ u := by
  unfold price
  rw [← reindex_val φ (evalArray X u) (Equiv.arrowCongr e.symm (Equiv.refl I))
      (Equiv.arrowCongr e.symm (Equiv.refl J)) (Equiv.arrowCongr e.symm (Equiv.refl K))]
  congr 1
  funext x y z
  exact test_reorder (RingHom.id ℂ) (fun i w => X w (x i) (y i) (z i)) e u

theorem price_blocks (b : A → Packet W L) :
    price X φ (blocks b) = ∏ i, price X φ (b i) := by
  unfold price
  rw [← prod_val φ (fun a => evalArray X (b a)),
    ← reindex_val φ (fun x y z => ∏ i, evalArray X (b i) (x i) (y i) (z i))
      (Equiv.curry A L I) (Equiv.curry A L J) (Equiv.curry A L K)]
  congr 1 <;> try exact Subsingleton.elim _ _
  funext x y z
  exact test_blocks (RingHom.id ℂ) (fun i w => X w (x i) (y i) (z i)) b

theorem price_cat (a : Packet W L) (b : Packet W M) :
    price X φ (cat a b) = price X φ a * price X φ b := by
  unfold price
  rw [← φ.tensor,← reindex_val φ (fun x y z =>
      evalArray X a x.1 y.1 z.1 * evalArray X b x.2 y.2 z.2)
      (Equiv.sumArrowEquivProdArrow L M I) (Equiv.sumArrowEquivProdArrow L M J)
      (Equiv.sumArrowEquivProdArrow L M K)]
  congr 1 <;> try exact Subsingleton.elim _ _
  funext x y z
  exact test_cat (RingHom.id ℂ) (fun i w => X w (x i) (y i) (z i)) a b

theorem price_purePower (L : Type) [Fintype L] (y : W → ℂ) :
    price X φ (purePower L y) = φ.val (∑ j, y j • X j) ^ Fintype.card L := by
  unfold price
  rw [← card_univ,← prod_const,← prod_val φ
    (fun _ : L => ∑ j, y j • X j)]
  congr 1
  funext x v z
  simp only [evalArray,LinearMap.coe_mk,AddHom.coe_mk,test_purePower,RingHom.id_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem price_span {S : Set (Packet W L)} {u : Packet W L} {q : ℝ} (hq : 0 ≤ q)
    (hu : u ∈ Submodule.span ℂ S) (h : ∀ v ∈ S, price X φ v ≤ q) :
    price X φ u ≤ (Fintype.card W : ℝ) ^ Fintype.card L * q := by
  obtain ⟨f,hcard,hS,he⟩ := Submodule.mem_span_set_iff_exists_finsupp_le_finrank.mp hu
  have hn : f.support.card ≤ Fintype.card W ^ Fintype.card L := by
    refine hcard.trans ((Submodule.finrank_le _).trans ?_)
    simp [Packet]
  rw [← he]
  let F (a : ↥f.support) := evalArray X (f a.val • a.val)
  have hF (a : ↥f.support) : φ.val (F a) ≤ q := by
    unfold F
    rw [map_smul]
    exact (φ.scale _ _).trans (h _ (hS a.property))
  have heq : evalArray X (f.sum (fun m r => r • m)) = fun x y z => ∑ a, F a x y z := by
    funext x y z
    rw [Finsupp.sum,map_sum]
    simp only [Finset.sum_apply,F]
    exact (sum_attach _ _).symm
  unfold price
  rw [heq]
  refine (φ.sum_le F).trans ((sum_le_sum (fun a _ => hF a)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hq

end SpechtRankExponents.MatrixTest
