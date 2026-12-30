module

public import SpechtRankExponents.NetTensor
public import InvariantTensorRank.Grid

/-! Lift the finite product approximation to a bound for a spectral point.
An ordered representative suffices before symmetrization. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation InvariantTensorRank InvariantTensorRank.Tensor
open InvariantTensorRank.Word InvariantTensorRank.Block MvPolynomial
namespace SpechtRankExponents.Net

abbrev Alphabet (I : Type) (h : ℕ) := Sym (Fin 3 → I) h

variable {I : Type} [Fintype I] {m n h : ℕ}

theorem value_group (φ : Point) (X : Array (Fin (m*h) → I)) :
    value φ (group X) = value φ X := by
  refine le_antisymm (value_pull φ X _) ?_
  have he : pull (group X) (J := legs (Fin (m*h) → I))
      (fun _ f j k => f (finProdFinEquiv (j,k))) = X := by
    ext x
    simp only [group, pull, Prod.mk.eta, Equiv.apply_symm_apply]
  simpa only [he] using value_pull φ (group X) (J := Fin (m*h) → I)
    (fun _ f j k => f (finProdFinEquiv (j,k)))

theorem value_lift_coords (φ : Point) {X : Array (Fin (m*h) → I)} (hX : Invariant X) :
    value φ (lift (coords X)) = value φ X := by
  rw [lift_coords hX, value_group]

theorem value_fixWord (φ : Point) (p : (Fin (m+n) → Alphabet I h) → ℂ)
    (w : Fin n → Alphabet I h) :
    value φ (lift (fixWord p w)) ≤ value φ (lift p) := by
  rw [lift_fixWord]
  exact value_slice _ _ _

theorem value_permute (φ : Point) (p : (Fin m → Alphabet I h) → ℂ)
    (σ : Equiv.Perm (Fin m)) : value φ (lift (permute p σ)) ≤ value φ (lift p) :=
  value_pull φ (lift p) (J := Fin m → Fin h → I) (fun _ f => f ∘ σ)

theorem value_join (φ : Point) (p : (Fin m → Alphabet I h) → ℂ)
    (q : (Fin n → Alphabet I h) → ℂ) :
    value φ (lift (Word.join p q)) ≤ value φ (lift p) * value φ (lift q) :=
  (value_pull φ (box (lift p) (lift q)) (J := Fin (m+n) → Fin h → I)
    (fun _ f => (fun j => f (Fin.castAdd n j),fun j => f (Fin.natAdd m j)))).trans_eq
      (value_box _ _ _)

variable [DecidableEq I]

/-- Ordered representative of a polynomial with a prescribed upper bound. -/
def Cost (φ : Point) (I : Type) [Fintype I] [DecidableEq I] (m : ℕ) (R : ℝ)
    (g : MvPolynomial (Alphabet I h) ℂ) : Prop :=
  ∃ p : (Fin m → Alphabet I h) → ℂ, value φ (lift p) ≤ R ∧ form p = g

variable {R S : ℝ} {g f : MvPolynomial (Alphabet I h) ℂ} {φ : Point}

theorem Cost.mul (hg : Cost φ I m R g) (hf : Cost φ I n S f) :
    Cost φ I (m+n) (R*S) (g*f) := by
  obtain ⟨p,hp,rfl⟩ := hg
  obtain ⟨q,hq,rfl⟩ := hf
  exact ⟨Word.join p q, (value_join _ _ _).trans
    (mul_le_mul hp hq (value_nonneg _ _) ((value_nonneg _ _).trans hp)),form_join p q⟩

theorem Cost.scalar (hg : Cost φ I m R g) (c : ℂ) : Cost φ I m R (c • g) := by
  obtain ⟨p,hp,rfl⟩ := hg
  exact ⟨c • p, (φ.scale (fun a b d => lift p ![a,b,d]) c).trans hp,
    map_smul (formLinear ℂ _ m) c p⟩

theorem Cost.residual (φ : Point) (a : Alphabet I h →₀ ℕ) (c : ℂ) (ha : a.degree = n) :
    Cost φ I n (((Fintype.card (Fin 3 → I) : ℝ)^h)^n) (monomial a c) := by
  obtain ⟨p,hp,he⟩ := Block.Cost.residual (I := legs I) a c ha
  exact ⟨p,(value_le_rank φ _).trans hp,he⟩

theorem Cost.one (φ : Point) (I : Type) [Fintype I] [DecidableEq I] (h : ℕ) :
    Cost φ I 0 1 (1 : MvPolynomial (Alphabet I h) ℂ) := by
  simpa using Cost.residual φ (I := I) (h := h) 0 1 (n := 0) (by simp)

theorem Cost.prod {B : Type*} (s : Finset B) (d : B → ℕ) (C : B → ℝ)
    (g : B → MvPolynomial (Alphabet I h) ℂ) (hg : ∀ i ∈ s, Cost φ I (d i) (C i) (g i)) :
    Cost φ I (∑ i ∈ s, d i) (∏ i ∈ s, C i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Cost.one φ I h
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact (hg i (Finset.mem_insert_self ..)).mul (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

theorem Cost.pow (hg : Cost φ I m R g) (n : ℕ) : Cost φ I (n*m) (R^n) (g^n) := by
  induction n with
  | zero => simpa using Cost.one φ I h
  | succ n ih =>
    rw [Nat.succ_mul,pow_succ,pow_succ]
    exact ih.mul hg

theorem value_from_form {p : (Fin m → Alphabet I h) → ℂ} (hp : Symmetric p)
    (hR : 0 ≤ R) (hs : form p ∈ Submodule.span ℂ {g | Cost φ I m R g}) :
    value φ (lift p) ≤ (Fintype.card (Alphabet I h) : ℝ)^m * R := by
  let S := {q : (Fin m → Alphabet I h) → ℂ | value φ (lift q) ≤ R}
  have hstable : ∀ q ∈ S, ∀ σ, permute q σ ∈ S :=
    fun q hq σ => (value_permute φ q σ).trans hq
  have he := value_span (I := Fin m → Fin h → I) φ (liftLinear ℂ (legs I) m h)
    (recover_span hp hstable hs) hR (fun _ hq => hq)
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at he
  exact he

end SpechtRankExponents.Net
