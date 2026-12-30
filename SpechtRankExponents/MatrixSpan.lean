module

public import SpechtRankExponents.MatrixRecovery

/-! A uniform bound on the number of residual positions in each word. -/
@[expose] public section
noncomputable section
open Finset MvPolynomial InvariantTensorRank
open scoped Classical

namespace SpechtRankExponents.MatrixTest

variable {W L : Type} [Fintype W] [Fintype L]

/-- A monomial of the remaining degree is a scalar multiple of the
coordinate of a single basis word. -/
theorem residual_word {n : ℕ} (b : W × W →₀ ℕ) (a : ℂ) (hb : b.degree = n) :
    ∃ u r : Fin n → W, monomial b a = a • coord (pureWord u) r := by
  let T := Σ j : W × W, Fin (b j)
  have hT : Fintype.card T = n := by
    simpa [T,Fintype.card_sigma,Finsupp.degree_eq_sum] using hb
  let e := Fintype.equivFinOfCardEq hT
  let h (i : Fin n) := (e.symm i).1
  refine ⟨fun i => (h i).2, fun i => (h i).1, ?_⟩
  have hp : (∏ i, X (h i) : Ring W) = ∏ j, X j ^ b j := by
    rw [← Equiv.prod_comp e (fun i => (X (h i) : Ring W))]
    simp [T,h,Fintype.prod_sigma]
  rw [coord_pureWord,smul_eq_C_mul,monomial_eq]
  change _ = _ * ∏ i, X (h i)
  rw [hp]
  exact congrArg (C a * ·) (Finsupp.prod_fintype _ _ (by simp))

/-- One free word followed by `k` blocks from the prescribed set. -/
def candidates (S : Set (Packet W L)) (k n : ℕ) :
    Set (Packet W (Fin n ⊕ (Fin k × L))) :=
  {z | ∃ (u : Fin n → W) (y : Fin k → Packet W L),
    (∀ i, y i ∈ S) ∧ z = cat (pureWord u) (blocks y)}

theorem regroup {S : Set (Packet W L)} {k n : ℕ} :
    Submodule.span ℂ (products (coordinateSet S) k n) ≤
      Submodule.span ℂ (coordinateSet (candidates S k n)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,a,g,hb,hg,rfl⟩
  obtain ⟨u,r,hu⟩ := residual_word b a hb
  change ∀ i, ∃ y ∈ S, ∃ w, g i = coord y w at hg
  choose y hy w hw using hg
  let z := cat (pureWord u) (blocks y)
  let v := Sum.elim r (fun p : Fin k × L => w p.1 p.2)
  have h : ∏ i, g i = coord (blocks y) (v ∘ Sum.inr) := by
    rw [coord_blocks]
    exact prod_congr rfl fun i _ => hw i
  have hz : z ∈ candidates S k n := ⟨u,y,hy,rfl⟩
  have he : monomial b a * ∏ i, g i = a • coord z v := by
    rw [hu,h,smul_mul_assoc]
    unfold z
    rw [coord_cat]
    rfl
  rw [he]
  exact (Submodule.span ℂ (coordinateSet (candidates S k n))).smul_mem a
    (Submodule.subset_span ⟨z,hz,v,rfl⟩)

theorem coordinateSet_nonzero {S : Set (Packet W L)}
    {x : Packet W L} (hx : x ∈ S) (hne : x ≠ 0) : Ideal.span (coordinateSet S) ≠ ⊥ := by
  intro he
  apply hne
  funext r
  have hm : coord x r ∈ Ideal.span (coordinateSet S) :=
    Ideal.subset_span ⟨x,hx,r,rfl⟩
  rw [he,Ideal.mem_bot] at hm
  rw [← coord_specialize x r,hm,map_zero]
  rfl

/-- Valuative control, followed by homogeneous extraction and recovery.
There is no dependence of the loss `c` on the number `k` of replaced blocks. -/
theorem repeated_span {S : Set (Packet W L)} {x : Packet W L}
    (hne : ∃ z ∈ S, z ≠ 0) (h : ∀ r, Dominated (coord x r) (coordinateSet S)) :
    ∃ c : ℕ, ∀ k : ℕ,
      ∃ e : (Fin (c*Fintype.card L) ⊕ (Fin k × L)) ≃ Fin (k+c) × L,
      reorder e.symm (blocks (fun _ : Fin (k+c) => x)) ∈
        Submodule.span ℂ (orbitSet (candidates S k (c*Fintype.card L))) := by
  obtain ⟨z,hz,hz'⟩ := hne
  have hs : ∀ y ∈ coordinateSet S, y.IsHomogeneous (Fintype.card L) := by
    rintro _ ⟨u,_,v,rfl⟩
    exact homogeneous_coord u v
  obtain ⟨c,hc⟩ := homogeneous_loss (coordinateSet_nonzero hz hz') hs
  refine ⟨c,fun k => ?_⟩
  have he : Fintype.card (Fin (c*Fintype.card L) ⊕ (Fin k × L)) =
      Fintype.card (Fin (k+c) × L) := by simp [add_mul,add_comm]
  let e := Fintype.equivOfCardEq he
  refine ⟨e,recover (fun r => ?_)⟩
  rw [coord_reorder,coord_blocks]
  apply regroup
  let a (i : Fin (k+c)) := fun j => (r ∘ e.symm) (i,j)
  simpa only [Nat.add_sub_cancel] using hc (k+c) (by omega)
    (fun i => coord x (a i)) (fun i => homogeneous_coord _ _) (fun i => h _)

end SpechtRankExponents.MatrixTest
