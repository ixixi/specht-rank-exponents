module

public import Mathlib.Data.Sym.Card
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Word

variable {A : Type*} {m n : ℕ}

def profile (x : Fin m → A) : Sym A m :=
  ⟨Finset.univ.val.map x, by simp⟩

theorem profile_surjective : Function.Surjective (profile (A := A) (m := m)) := by
  rintro ⟨s,hs⟩
  subst m
  induction s using Quot.inductionOn with
  | _ l =>
    refine ⟨l.get, Sym.ext ?_⟩
    change Finset.univ.val.map l.get = (l : Multiset A)
    rw [Fin.univ_val_map, List.ofFn_get]

def rep (s : Sym A m) : Fin m → A := Classical.choose (profile_surjective s)

theorem profile_rep (s : Sym A m) : profile (rep s) = s :=
  Classical.choose_spec (profile_surjective s)

theorem profile_perm (x : Fin m → A) (σ : Equiv.Perm (Fin m)) :
    profile (x ∘ σ) = profile x := by
  apply Sym.ext
  change Finset.univ.val.map (x ∘ σ) = Finset.univ.val.map x
  rw [Fin.univ_val_map, Fin.univ_val_map]
  exact Quot.sound (σ.ofFn_comp_perm x)

theorem perm_of_profile {x y : Fin m → A} (h : profile x = profile y) :
    ∃ σ : Equiv.Perm (Fin m), y ∘ σ = x := by
  classical
  have hcard (z : Fin m → A) (a : A) :
      Fintype.card {i // z i = a} = Multiset.count a (profile z : Multiset A) := by
    rw [Fintype.card_subtype]
    change _ = Multiset.count a (Finset.univ.val.map z)
    rw [Multiset.count_map]
    simp_rw [eq_comm (a := a)]
    rfl
  let e (a : A) : {i // x i = a} ≃ {i // y i = a} :=
    Fintype.equivOfCardEq (by rw [hcard, hcard, h])
  refine ⟨(Equiv.sigmaFiberEquiv x).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv y)), ?_⟩
  funext i
  exact (e (x i) ⟨i,rfl⟩).property

theorem profile_card (A : Type*) [Fintype A] [DecidableEq A] (m : ℕ) :
    Fintype.card (Sym A m) = (Fintype.card A + m - 1).choose m :=
  Sym.card_sym_eq_choose m

end Word
end InvariantTensorRank
