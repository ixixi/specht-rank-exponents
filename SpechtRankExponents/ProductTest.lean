module

public import SpechtRankExponents.MatrixBound

/-! Testing all one-block replacements at once. -/

@[expose] public section
noncomputable section
open Finset SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents.MatrixTest

abbrev FieldOf (W : Type) := FractionRing (Ring W)

abbrev embed (W : Type) := algebraMap (Ring W) (FieldOf W)

variable {W A : Type} [Fintype W] [Fintype A] {m : ℕ}

/-- Coordinate version of the valuation inequality. Finite minima of
orders are maxima of the corresponding multiplicative values. -/
def Criterion (y : A → W → ℂ) (S : Set (Packet W (Fin m))) : Prop :=
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation (FieldOf W) Γ),
    (∀ p, v (embed W p) ≤ 1) →
    ∃ i : A, ∃ b ∈ S, ∃ r, ∀ j, v (embed W (row (y i) j))^m ≤ v (embed W (coord b r))

def batch (m : ℕ) (y : A → W → ℂ) : Packet W (A × Fin m) :=
  blocks (fun i => purePower (Fin m) (y i))

def swapBlock (y : A → W → ℂ) (i : A) (b : Packet W (Fin m)) : Packet W (A × Fin m) :=
  blocks (fun j => if j = i then b else purePower (Fin m) (y j))

def alternatives (y : A → W → ℂ) (S : Set (Packet W (Fin m))) :
    Set (Packet W (A × Fin m)) := {z | ∃ i, ∃ b ∈ S, z = swapBlock y i b}

omit [Fintype W] in
theorem alternatives_nonzero [Nonempty A] {y : A → W → ℂ}
    (hy : ∀ i, y i ≠ 0) {S : Set (Packet W (Fin m))} (hs : ∃ b ∈ S, b ≠ 0) :
    ∃ z ∈ alternatives y S, z ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty A›
  obtain ⟨b,hb,hb'⟩ := hs
  obtain ⟨u,hu⟩ := Function.ne_iff.mp hb'
  choose w hw using fun i => Function.ne_iff.mp (hy i)
  let x (p : A × Fin m) := if p.1 = i then u p.2 else w p.1
  refine ⟨swapBlock y i b,⟨i,b,hb,rfl⟩,fun he => ?_⟩
  have hh : swapBlock y i b x ≠ 0 := by
    unfold swapBlock blocks
    apply prod_ne_zero_iff.mpr
    intro j _
    by_cases h : j = i
    · subst j
      simpa [x] using hu
    · simp only [h,ite_false,purePower,x]
      exact prod_ne_zero_iff.mpr fun _ _ => hw j
  exact hh (congrFun he x)

theorem dominate_batch [Nonempty W] {y : A → W → ℂ}
    {S : Set (Packet W (Fin m))} (h : Criterion y S) (u : A × Fin m → W) :
    Dominated (coord (batch m y) u) (coordinateSet (alternatives y S)) := by
  intro Γ inst v hv
  obtain ⟨i,b,hb,r,hr⟩ := h Γ v hv
  let t (p : A × Fin m) := if p.1 = i then r p.2 else u p
  refine ⟨_,⟨_,⟨i,b,hb,rfl⟩,t,rfl⟩,?_⟩
  unfold batch swapBlock
  rw [coord_blocks,coord_blocks,map_prod,map_prod,map_prod,map_prod]
  apply prod_le_prod
  intro j _
  by_cases he : j = i
  · subst j
    simp only [ite_true,t,coord_purePower,map_prod]
    obtain ⟨q,_,hq⟩ := univ.exists_max_image
      (fun j => v (embed W (row (y i) j))) univ_nonempty
    refine le_trans ?_ (hr q)
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod (s := (univ : Finset (Fin m)))
        (f := fun k => v (embed W (row (y i) (u (i,k)))))
        (g := fun _ => v (embed W (row (y i) q))) (fun k _ => hq _ (mem_univ _))
  · simp [he,t]

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable (X : W → I → J → K → ℂ) (φ : Point)

theorem swap_price (y : A → W → ℂ) (i : A) (b : Packet W (Fin m)) :
    price X φ (swapBlock y i b) * φ.val (∑ j, y i j • X j)^m =
      price X φ (batch m y) * price X φ b := by
  unfold swapBlock batch
  rw [price_blocks,price_blocks,← prod_erase_mul univ _ (mem_univ i),
    ← prod_erase_mul univ (fun k => price X φ (purePower (Fin m) (y k))) (mem_univ i)]
  have he : (∏ j ∈ univ.erase i, price X φ
      (if j = i then b else purePower (Fin m) (y j))) =
      ∏ j ∈ univ.erase i, price X φ (purePower (Fin m) (y j)) := by
    apply prod_congr rfl
    intro j hj
    rw [ite_eq_right (mem_erase.mp hj).1]
  rw [he,ite_eq_left rfl,price_purePower,Fintype.card_fin,mul_right_comm]

theorem price_pos {f : I → J → K → ℂ} (hf : f ≠ 0) : 0 < φ.val f := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hj
  exact zero_lt_one.trans_le ((φ.nonzero (f := f) (x := i) (y := j) (z := k) hk).le (φ.upper f))

theorem product_bound [Nonempty W] [Nonempty A] {y : A → W → ℂ}
    (hy : ∀ i, ∑ j, y i j • X j ≠ 0)
    {S : Set (Packet W (Fin m))} (hs : ∃ b ∈ S, b ≠ 0) (h : Criterion y S)
    {q : ℝ} (hq : 0 ≤ q) (hb : ∀ b ∈ S, price X φ b ≤ q) :
    ∃ i, φ.val (∑ j, y i j • X j)^m ≤
      (Fintype.card W : ℝ)^(Fintype.card A * m) * q := by
  let p (i : A) := φ.val (∑ j, y i j • X j)^m
  have hp (i : A) : 0 < p i := pow_pos (price_pos φ (hy i)) _
  obtain ⟨a,_,ha⟩ := univ.exists_min_image p univ_nonempty
  let P := price X φ (batch m y)
  have hP : 0 < P := by
    unfold P batch
    rw [price_blocks]
    apply prod_pos
    intro i _
    rw [price_purePower,Fintype.card_fin]
    exact hp i
  have hy' (i : A) : y i ≠ 0 := by
    intro he
    apply hy i
    simp [he]
  have hu : ∀ z ∈ alternatives y S, price X φ z ≤ P * q / p a := by
    rintro _ ⟨i,b,hb',rfl⟩
    rw [le_div_iff₀ (hp a)]
    refine (mul_le_mul_of_nonneg_left (ha i (mem_univ _)) (price_nonneg _ _ _)).trans ?_
    unfold p
    rw [swap_price]
    exact mul_le_mul_of_nonneg_left (hb b hb') hP.le
  have he := bound X φ (alternatives_nonzero hy' hs) (dominate_batch h)
    (div_nonneg (mul_nonneg hP.le hq) (hp a).le) hu
  rw [Fintype.card_prod,Fintype.card_fin,← mul_div_assoc,le_div_iff₀ (hp a)] at he
  exact ⟨a,le_of_mul_le_mul_left (he.trans_eq (by ring)) hP⟩

end SpechtRankExponents.MatrixTest
