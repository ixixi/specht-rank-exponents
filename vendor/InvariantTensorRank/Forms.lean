module

public import InvariantTensorRank.Compression
public import InvariantTensorRank.Products
public import Mathlib.Data.Fintype.Perm

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Word

open MvPolynomial

variable {A K : Type*} {m n : ℕ}

def counts (w : Fin m → A) : A →₀ ℕ := ∑ i, Finsupp.single (w i) 1

theorem counts_degree (w : Fin m → A) : (counts w).degree = m := by
  simp [counts, Finsupp.degree_single]

theorem counts_profile (w : Fin m → A) :
    Finsupp.toMultiset (counts w) = (profile w : Multiset A) := by
  rw [counts, Finsupp.toMultiset_sum]
  simp only [Finsupp.toMultiset_single, one_smul]
  change (Finset.univ.val.map (fun i => {w i} : Fin m → Multiset A)).sum =
    Finset.univ.val.map w
  simpa only [Multiset.map_map, Function.comp_def] using
    Multiset.sum_map_singleton (Finset.univ.val.map w)

theorem perm_of_counts {x y : Fin m → A} (h : counts x = counts y) :
    ∃ σ : Equiv.Perm (Fin m), y ∘ σ = x := by
  apply perm_of_profile
  apply Sym.ext
  rw [← counts_profile, ← counts_profile, h]

theorem exists_counts (a : A →₀ ℕ) (h : a.degree = m) : ∃ w : Fin m → A, counts w = a := by
  classical
  have ha : (Finsupp.toMultiset a).card = m := by rw [Finsupp.card_toMultiset]; exact h
  let s := Sym.mk (Finsupp.toMultiset a) ha
  refine ⟨rep s, ?_⟩
  apply (Multiset.toFinsupp.symm.injective)
  change Finsupp.toMultiset (counts (rep s)) = Finsupp.toMultiset a
  rw [counts_profile, profile_rep]
  rfl

theorem counts_append (x : Fin m → A) (y : Fin n → A) :
    counts (Fin.append x y) = counts x + counts y := by
  simp only [counts, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

def Symmetric (p : (Fin m → A) → K) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) w, p (w ∘ σ) = p w

def permute (p : (Fin m → A) → K) (σ : Equiv.Perm (Fin m)) : (Fin m → A) → K :=
  fun w => p (w ∘ σ)

def join (p : (Fin m → A) → K) (q : (Fin n → A) → K) [Mul K] :
    (Fin (m+n) → A) → K :=
  fun w => p (fun j => w (Fin.castAdd n j)) * q (fun j => w (Fin.natAdd m j))

theorem symm_eq {p : (Fin m → A) → K} (hp : Symmetric p) {x y : Fin m → A}
    (he : counts x = counts y) : p x = p y := by
  obtain ⟨σ,rfl⟩ := perm_of_counts he
  exact hp σ y

variable [Field K]

def symSum (p : (Fin m → A) → K) : (Fin m → A) → K :=
  ∑ σ : Equiv.Perm (Fin m), permute p σ

theorem symmetric_sum (p : (Fin m → A) → K) : Symmetric (symSum p) := by
  intro σ w
  simp only [symSum, Finset.sum_apply]
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => p (w ∘ τ))

variable [Fintype A]

def form (p : (Fin m → A) → K) : MvPolynomial A K :=
  ∑ w, monomial (counts w) (p w)

def formLinear (K A : Type*) [Field K] [Fintype A] (m : ℕ) :
    ((Fin m → A) → K) →ₗ[K] MvPolynomial A K where
  toFun := form
  map_add' := by intros; simp [form, Finset.sum_add_distrib]
  map_smul' := by intros; simp [form, Finset.smul_sum, smul_monomial]

theorem form_homogeneous (p : (Fin m → A) → K) : (form p).IsHomogeneous m :=
  IsHomogeneous.sum _ _ _ fun w _ => isHomogeneous_monomial _ (counts_degree w)

theorem form_permute (p : (Fin m → A) → K) (σ : Equiv.Perm (Fin m)) :
    form (permute p σ) = form p := by
  let e : Equiv.Perm (Fin m → A) := Equiv.arrowCongr σ.symm (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ fun w => ?_
  change monomial (counts w) (p (w ∘ σ)) = monomial (counts (w ∘ σ)) (p (w ∘ σ))
  rw [show counts (w ∘ σ) = counts w from
    Equiv.sum_comp σ (fun i => Finsupp.single (w i) 1)]

theorem form_join (p : (Fin m → A) → K) (q : (Fin n → A) → K) :
    form (join p q) = form p * form q := by
  unfold form
  rw [← Equiv.sum_comp (Fin.appendEquiv m n), Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change monomial (counts (Fin.append x y)) (join p q (Fin.append x y)) = _
  simp [join, counts_append]

theorem form_coeff [DecidableEq A] (p : (Fin m → A) → K) (a : A →₀ ℕ) :
    (form p).coeff a = ∑ w ∈ Finset.univ.filter (fun w : Fin m → A => counts w = a), p w := by
  simp [form, coeff_monomial, Finset.sum_filter]

theorem symm_coeff [DecidableEq A] {p : (Fin m → A) → K} (hp : Symmetric p)
    (v : Fin m → A) :
    (form p).coeff (counts v) =
      ((Finset.univ.filter (fun w : Fin m → A => counts w = counts v)).card : K) * p v := by
  rw [form_coeff]
  refine (Finset.sum_congr rfl (g := fun _ => p v)
    fun w hw => symm_eq hp (Finset.mem_filter.mp hw).2).trans ?_
  simp

theorem form_injective [CharZero K] {p q : (Fin m → A) → K}
    (hp : Symmetric p) (hq : Symmetric q) (he : form p = form q) : p = q := by
  classical
  funext v
  have e := congrArg (fun f : MvPolynomial A K => f.coeff (counts v)) he
  simp only [symm_coeff hp, symm_coeff hq] at e
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr ?_) e
  exact Finset.card_ne_zero.mpr ⟨v, by simp⟩

theorem form_ne_zero [CharZero K] {p : (Fin m → A) → K}
    (hp : Symmetric p) (hne : p ≠ 0) : form p ≠ 0 := by
  intro h
  exact hne (form_injective hp (q := 0) (by intro σ w; rfl) (by simpa [form] using h))


theorem form_symSum (p : (Fin m → A) → K) :
    form (symSum p) = (Fintype.card (Equiv.Perm (Fin m)) : K) • form p := by
  change formLinear K A m (∑ σ, permute p σ) = _
  rw [map_sum]
  change (∑ σ, form (permute p σ)) = _
  simp [form_permute, Nat.cast_smul_eq_nsmul]

theorem recover_span [CharZero K] {p : (Fin m → A) → K} (hp : Symmetric p)
    {S : Set ((Fin m → A) → K)} (hs : ∀ q ∈ S, ∀ σ, permute q σ ∈ S)
    (h : form p ∈ Submodule.span K (form '' S)) : p ∈ Submodule.span K S := by
  have hh : form p ∈ (Submodule.span K S).map (formLinear K A m) := by
    rw [Submodule.map_span]; exact h
  obtain ⟨q,hq,he⟩ := Submodule.mem_map.mp hh
  change form q = form p at he
  let c : K := Fintype.card (Equiv.Perm (Fin m))
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
  have hsym : Symmetric (c • p) := by intro σ w; simp [hp σ w]
  have e : c • p = symSum q := by
    refine form_injective hsym (symmetric_sum _) ?_
    rw [form_symSum, he]
    exact map_smul (formLinear K A m) c p
  apply ((Submodule.span K S).smul_mem_iff hc).mp
  rw [e]
  refine Submodule.sum_mem _ fun σ _ => ?_
  clear e he
  induction hq using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (hs x hx σ)
  | zero => exact (Submodule.span K S).zero_mem
  | add _ _ _ _ hx hy => exact (Submodule.span K S).add_mem hx hy
  | smul a _ _ hx => exact (Submodule.span K S).smul_mem a hx

end Word

namespace Block

open Word Tensor
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable {I : ι → Type*} [∀ i, Fintype (I i)] {m h n : ℕ}

theorem rank_permute (p : (Fin m → Sym (∀ i, I i) h) → K) (σ : Equiv.Perm (Fin m)) :
    rank (lift (permute p σ)) ≤ rank (lift p) :=
  rank_pull (lift p) (J := fun i => Fin m → Fin h → I i) (fun _ f => f ∘ σ)

theorem rank_join (p : (Fin m → Sym (∀ i, I i) h) → K)
    (q : (Fin n → Sym (∀ i, I i) h) → K) :
    rank (lift (Word.join p q)) ≤ rank (lift p) * rank (lift q) :=
  (rank_pull (box (lift p) (lift q)) (J := fun i => Fin (m+n) → Fin h → I i)
    (fun _ f => (fun j => f (Fin.castAdd n j), fun j => f (Fin.natAdd m j)))).trans
      (rank_box _ _)

def low (K : Type*) [Field K] (I : ι → Type*) [∀ i, Fintype (I i)] (m h : ℕ) (R : ℝ) :=
  {q : (Fin m → Sym (∀ i, I i) h) → K | (rank (lift q) : ℝ) ≤ R}

theorem rank_from_form [CharZero K] [∀ i, DecidableEq (I i)]
    {p : (Fin m → Sym (∀ i, I i) h) → K} (hp : Symmetric p)
    {R : ℝ} (hR : 0 ≤ R)
    (hs : form p ∈ Submodule.span K (form '' low K I m h R)) :
    (rank (lift p) : ℝ) ≤ (Fintype.card (Sym (∀ i, I i) h) : ℝ) ^ m * R := by
  have hstable : ∀ q ∈ low K I m h R, ∀ σ, permute q σ ∈ low K I m h R := by
    intro q hq σ
    change (rank (lift q) : ℝ) ≤ R at hq
    change (rank (lift (permute q σ)) : ℝ) ≤ R
    exact (Nat.cast_le.mpr (rank_permute q σ)).trans hq
  exact compress (recover_span hp hstable hs) hR (fun _ hq => hq)

end Block
end InvariantTensorRank
