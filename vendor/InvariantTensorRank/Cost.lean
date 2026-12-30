module

public import InvariantTensorRank.Contraction

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Word

open MvPolynomial

variable {A K : Type*} {m n : ℕ} [Field K]

def copies (p : (Fin m → A) → K) (u : ℕ) : (Fin (u*m) → A) → K :=
  fun w => ∏ j : Fin u, p fun i => w (finProdFinEquiv (j,i))

theorem prod_monomial {B : Type*} (s : Finset B) (d : B → A →₀ ℕ) (c : B → K) :
    ∏ i ∈ s, monomial (d i) (c i) = monomial (∑ i ∈ s, d i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

theorem form_copies [Fintype A] (p : (Fin m → A) → K) (u : ℕ) :
    form (copies p u) = form p ^ u := by
  let e : (Fin (u*m) → A) ≃ (Fin u → Fin m → A) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)
  have h : form p ^ u = ∏ _j : Fin u, form p := by simp
  rw [h]
  unfold form
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv e _ _ fun w => ?_
  rw [prod_monomial]
  have hw : counts w = ∑ j : Fin u, counts (e w j) := by
    unfold counts
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    rfl
  rw [hw]
  rfl

theorem form_single [Fintype A] [DecidableEq A] (w : Fin m → A) (c : K) :
    form (fun v => if v = w then c else 0) = monomial (counts w) c := by
  simp [form, apply_ite]

end Word

namespace Block

open MvPolynomial Word Tensor

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable {I : ι → Type*} [∀ i, Fintype (I i)] {m h n : ℕ}

theorem rank_copies (p : (Fin m → Sym (∀ i, I i) h) → K) (u : ℕ) :
    rank (lift (copies p u)) ≤ rank (power (lift p) u) :=
  rank_pull (power (lift p) u) (J := fun i => Fin (u*m) → Fin h → I i)
    (fun _ f j k => f (finProdFinEquiv (j,k)))

variable [∀ i, DecidableEq (I i)]

/-- A form can be represented by an ordered block tensor of bounded rank. -/
def Cost (I : ι → Type*) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (m : ℕ) (R : ℝ) (g : MvPolynomial (Sym (∀ i, I i) h) K) : Prop :=
  g ∈ form '' low K I m h R

variable {R S : ℝ} {g f : MvPolynomial (Sym (∀ i, I i) h) K}

theorem Cost.mono (hg : Cost I m R g) (he : R ≤ S) : Cost I m S g := by
  obtain ⟨p,hp,rfl⟩ := hg
  exact ⟨p,le_trans (show (rank (lift p) : ℝ) ≤ R from hp) he,rfl⟩

theorem Cost.nonneg (hg : Cost I m R g) : 0 ≤ R := by
  obtain ⟨p,hp,_⟩ := hg
  exact le_trans (Nat.cast_nonneg (rank (lift p))) hp

theorem Cost.mul (hg : Cost I m R g) (hf : Cost I n S f) : Cost I (m+n) (R*S) (g*f) := by
  obtain ⟨p,hp,rfl⟩ := hg
  obtain ⟨q,hq,rfl⟩ := hf
  change (rank (lift p) : ℝ) ≤ R at hp
  change (rank (lift q) : ℝ) ≤ S at hq
  refine ⟨Word.join p q, ?_, form_join p q⟩
  change (rank (lift (Word.join p q)) : ℝ) ≤ R * S
  refine le_trans (Nat.cast_le.mpr (rank_join p q)) ?_
  rw [Nat.cast_mul]
  exact mul_le_mul hp hq (by positivity) ((Nat.cast_nonneg _).trans hp)

theorem Cost.scalar (hg : Cost I m R g) (c : K) : Cost I m R (c • g) := by
  obtain ⟨p,hp,rfl⟩ := hg
  refine ⟨c • p, ?_, map_smul (formLinear K _ m) c p⟩
  change (rank (lift p) : ℝ) ≤ R at hp
  exact (Nat.cast_le.mpr (rank_smul (lift p) c)).trans hp

theorem Cost.residual (a : Sym (∀ i, I i) h →₀ ℕ) (c : K) (ha : a.degree = n) :
    Cost I n (((Fintype.card (∀ i, I i) : ℝ)^h)^n) (monomial a c) := by
  obtain ⟨w,rfl⟩ := exists_counts a ha
  refine ⟨_, ?_, form_single w c⟩
  let p : (Fin n → Sym (∀ i, I i) h) → K := fun v => if v = w then c else 0
  change (rank (lift p) : ℝ) ≤ _
  refine (Nat.cast_le.mpr (rank_le_card _)).trans ?_
  rw [card_words, card_words, Nat.cast_pow, Nat.cast_pow]

theorem Cost.one (I : ι → Type*) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] (h : ℕ) :
    Cost I 0 1 (1 : MvPolynomial (Sym (∀ i, I i) h) K) := by
  simpa using Cost.residual (I := I) (h := h) 0 (1 : K) (n := 0) (by simp)

theorem Cost.prod {B : Type*} (s : Finset B) (d : B → ℕ) (C : B → ℝ)
    (g : B → MvPolynomial (Sym (∀ i, I i) h) K) (hg : ∀ i ∈ s, Cost I (d i) (C i) (g i)) :
    Cost I (∑ i ∈ s, d i) (∏ i ∈ s, C i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Cost.one (K := K) I h
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact (hg i (Finset.mem_insert_self ..)).mul (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

theorem Cost.copies_bound (p : (Fin m → Sym (∀ i, I i) h) → K) (u : ℕ) :
    Cost I (u*m) (rank (power (lift p) u)) (form p ^ u) :=
  ⟨copies p u,(Nat.cast_le (α := ℝ)).mpr (rank_copies p u),form_copies p u⟩

end Block
end InvariantTensorRank
