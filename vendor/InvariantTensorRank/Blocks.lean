module

public import InvariantTensorRank.Asymptotic
public import InvariantTensorRank.Words

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Block

open Tensor Word

variable {K ι : Type*} {I : ι → Type*} {m h n : ℕ}

/-- Each column of a block is a joint basis letter, one entry on every leg. -/
def letter (x : ∀ i, Fin h → I i) : Sym (∀ i, I i) h :=
  profile fun j i => x i j

def read (s : Sym (∀ i, I i) h) : ∀ i, Fin h → I i :=
  fun i j => rep s j i

theorem letter_read (s : Sym (∀ i, I i) h) : letter (read s) = s := profile_rep _

def lift (p : (Fin m → Sym (∀ i, I i) h) → K) :
    (∀ i, Fin m → Fin h → I i) → K :=
  fun x => p fun j => letter fun i => x i j

theorem lift_read (p : (Fin m → Sym (∀ i, I i) h) → K) (w : Fin m → Sym (∀ i, I i) h) :
    lift p (fun i j => read (w j) i) = p w := by simp [lift, letter_read]

def group (X : (∀ i, Fin (m*h) → I i) → K) :
    (∀ i, Fin m → Fin h → I i) → K :=
  pull X fun _ x j => x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

def coords (X : (∀ i, Fin (m*h) → I i) → K) : (Fin m → Sym (∀ i, I i) h) → K :=
  fun w => group X fun i j => read (w j) i

/-- Reindex blocks and permute letters inside the individual blocks. -/
theorem group_perm {X : (∀ i, Fin (m*h) → I i) → K} (hX : Invariant X)
    (σ : Equiv.Perm (Fin m)) (τ : Fin m → Equiv.Perm (Fin h))
    (x : ∀ i, Fin m → Fin h → I i) :
    group X (fun i j k => x i (σ j) (τ j k)) = group X x := by
  let e := (Equiv.prodCongrRight τ).trans (Equiv.prodCongr σ (Equiv.refl _))
  let π := finProdFinEquiv.symm.trans (e.trans finProdFinEquiv)
  refine Eq.trans ?_ (hX π (fun i j => x i (finProdFinEquiv.symm j).1
    (finProdFinEquiv.symm j).2))
  unfold group pull
  congr 1
  funext i j
  simp [π, e]

theorem symmetric_coords {X : (∀ i, Fin (m*h) → I i) → K} (hX : Invariant X)
    (σ : Equiv.Perm (Fin m)) (w : Fin m → Sym (∀ i, I i) h) :
    coords X (w ∘ σ) = coords X w :=
  group_perm hX σ (fun _ => Equiv.refl _) (fun i j => read (w j) i)

theorem lift_coords {X : (∀ i, Fin (m*h) → I i) → K} (hX : Invariant X) :
    lift (coords X) = group X := by
  funext x
  let v (j : Fin m) (k : Fin h) (i : ι) := x i j k
  choose τ hτ using fun j => perm_of_profile (profile_rep (profile (v j)))
  refine Eq.trans ?_ (group_perm hX (Equiv.refl _) τ x)
  unfold lift coords
  congr 1
  funext i j k
  exact (congrFun (congrFun (hτ j) k) i).symm

def fixWord (p : (Fin (m+n) → Sym (∀ i, I i) h) → K)
    (w : Fin n → Sym (∀ i, I i) h) : (Fin m → Sym (∀ i, I i) h) → K :=
  fun v => p (Fin.append v w)

/-- Evaluation at an orbit coordinate is a product of evaluations at local words. -/
theorem lift_fixWord (p : (Fin (m+n) → Sym (∀ i, I i) h) → K)
    (w : Fin n → Sym (∀ i, I i) h) :
    lift (fixWord p w) = slice (lift p) (fun i j => read (w j) i) := by
  funext x
  unfold lift fixWord slice pull
  congr 1
  funext j
  induction j using Fin.addCases with
  | left j => simp
  | right j => simp [letter_read]

variable [Field K] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)]

theorem rank_group (X : (∀ i, Fin (m*h) → I i) → K) :
    rank (group X) = rank X := by
  refine le_antisymm (rank_pull _ _) ?_
  have e : pull (group X) (J := fun i => Fin (m*h) → I i)
      (fun _ f j k => f (finProdFinEquiv (j,k))) = X := by
    ext x
    simp only [group, pull, Prod.mk.eta, Equiv.apply_symm_apply]
  simpa only [e] using rank_pull (group X) (J := fun i => Fin (m*h) → I i)
    (fun _ f j k => f (finProdFinEquiv (j,k)))

theorem rank_lift_coords {X : (∀ i, Fin (m*h) → I i) → K} (hX : Invariant X) :
    rank (lift (coords X)) = rank X := by rw [lift_coords hX, rank_group]

theorem asymptotic_lift_coords {X : (∀ i, Fin (m*h) → I i) → K} (hX : Invariant X) :
    asymptoticRank (lift (coords X)) ≤ asymptoticRank X := by
  rw [lift_coords hX]
  exact asymptotic_pull _ _

theorem asymptotic_fixWord (p : (Fin (m+n) → Sym (∀ i, I i) h) → K)
    (w : Fin n → Sym (∀ i, I i) h) :
    asymptoticRank (lift (fixWord p w)) ≤ asymptoticRank (lift p) := by
  rw [lift_fixWord]
  exact asymptotic_slice _ _

end Block
end InvariantTensorRank
