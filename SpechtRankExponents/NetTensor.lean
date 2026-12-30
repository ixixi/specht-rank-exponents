module

public import SpechtRankExponents.NetDefs
public import InvariantTensorRank.Compression
public import Mathlib.Tactic.FinCases

/-! The spectral point respects A1's pullbacks, products and coordinate
slices. The dimension factor for a span is taken before lifting. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation InvariantTensorRank InvariantTensorRank.Tensor
namespace SpechtRankExponents.Net

abbrev legs (I : Type) : Fin 3 → Type := fun _ => I

variable {I J : Type} [Fintype I] [Fintype J] {m n : ℕ}

omit [Fintype I] in
theorem vec_eta (x : Fin 3 → I) : ![x 0, x 1, x 2] = x := by
  funext i
  fin_cases i <;> rfl

theorem value_nonneg (φ : Point) (X : Array I) : 0 ≤ value φ X := φ.nonneg _

theorem one_le_value (φ : Point) {X : Array I} (hX : X ≠ 0) : 1 ≤ value φ X := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hX
  change X x ≠ 0 at hx
  have hu : φ.AtMost (fun a b c => X ![a,b,c]) (value φ X) := φ.upper (fun a b c => X ![a,b,c])
  refine (φ.nonzero (f := fun a b c => X ![a,b,c]) (x := x 0) (y := x 1) (z := x 2) ?_).le hu
  rwa [vec_eta]

theorem value_le_rank (φ : Point) (X : Array I) : value φ X ≤ rank X := by
  obtain ⟨a,u,h⟩ := rank_spec X
  have hh : φ.AtMost (fun x y z => X ![x,y,z]) (Fintype.card (Fin (rank X))) := by
    apply φ.decomposes (fun i x => a i * u i 0 x) (fun i y => u i 1 y) (fun i z => u i 2 z)
    intro x y z
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.prod_univ_succ, mul_assoc]
  rw [Fintype.card_fin] at hh
  exact (φ.lower _).le hh

theorem value_pull (φ : Point) (X : Array I) (f : Fin 3 → J → I) :
    value φ (pull X f) ≤ value φ X := by
  refine le_trans (le_of_eq ?_) (φ.restrict (fun a b c => X ![a,b,c]) (f 0) (f 1) (f 2))
  unfold value
  congr 1
  funext a b c
  unfold pull
  congr 1
  funext i
  fin_cases i <;> rfl

theorem value_box (φ : Point) (X : Array I) (Y : Array J) :
    value φ (box X Y) = value φ X * value φ Y := by
  unfold value
  rw [← φ.tensor]
  congr 1
  funext a b c
  unfold box
  congr 2 <;> funext i <;> fin_cases i <;> rfl

theorem value_power (φ : Point) (X : Array I) (m : ℕ) :
    value φ (power X m) = value φ X ^ m := by
  unfold value
  rw [← φ.pow_val]
  congr 1
  funext a b c
  unfold power Point.powArray
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1
  funext i
  fin_cases i <;> rfl

theorem value_sum_le (φ : Point) {B : Type*} (s : Finset B) (X : B → Array I) (R : ℝ)
    (h : ∀ j ∈ s, value φ (X j) ≤ R) : value φ (∑ j ∈ s, X j) ≤ s.card * R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [value, φ.zero]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm _ R]
    exact (φ.add (fun a b c => X j ![a,b,c]) (fun a b c => (∑ l ∈ s, X l) ![a,b,c])).trans
      (add_le_add (h _ (Finset.mem_insert_self ..))
        (ih fun l hl => h l (Finset.mem_insert_of_mem hl)))

theorem value_span (φ : Point) {B : Type*} [Fintype B] (L : (B → ℂ) →ₗ[ℂ] Array I)
    {S : Set (B → ℂ)} {p : B → ℂ} (hp : p ∈ Submodule.span ℂ S)
    {R : ℝ} (hR : 0 ≤ R) (h : ∀ q ∈ S, value φ (L q) ≤ R) :
    value φ (L p) ≤ Fintype.card B * R := by
  obtain ⟨c,hc,hs,rfl⟩ := Submodule.mem_span_set_iff_exists_finsupp_le_finrank.mp hp
  have hcard := hc.trans (Submodule.finrank_le _)
  rw [Module.finrank_pi] at hcard
  rw [Finsupp.sum, map_sum]
  refine (value_sum_le φ _ _ R ?_).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hR)
  intro q hq
  rw [map_smul]
  exact (φ.scale (fun a b d => L q ![a,b,d]) _).trans (h q (hs hq))

theorem value_slice (φ : Point) (X : Array (Fin (m+n) → I)) (w : Fin 3 → Fin n → I) :
    value φ (slice X w) ≤ value φ X :=
  value_pull φ X (fun i x => Fin.append x (w i))

/-- Expand the last n coordinates and embed each slice back by local
zero extensions. -/
theorem value_remainder (φ : Point) (X : Array (Fin (m+n) → I)) (R : ℝ)
    (h : ∀ w : Fin 3 → Fin n → I, value φ (slice X w) ≤ R) :
    value φ X ≤ (Fintype.card (Fin 3 → I) : ℝ) ^ n * R := by
  classical
  let head := fun f : Fin (m+n) → I => fun j => f (Fin.castAdd n j)
  let tail := fun f : Fin (m+n) → I => fun j => f (Fin.natAdd m j)
  let Y : (Fin 3 → Fin n → I) → Array (Fin (m+n) → I) :=
    fun w x => if (fun i => tail (x i)) = w then X x else 0
  have hs : ∑ w, Y w = X := by ext x; simp [Finset.sum_apply,Y]
  have hY (w : Fin 3 → Fin n → I) : value φ (Y w) ≤ R := by
    let u (i : Fin 3) (f : Fin (m+n) → I) := if tail f = w i then (1 : ℂ) else 0
    refine le_trans (le_of_eq ?_) ((φ.select
      (fun a b c => slice X w ![a,b,c]) head head head (u 0) (u 1) (u 2)).trans (h w))
    unfold value
    congr 1
    funext a b c
    have ht : (fun i => tail (![a,b,c] i)) = w ↔
        tail a = w 0 ∧ tail b = w 1 ∧ tail c = w 2 := by
      constructor
      · intro he
        exact ⟨congrFun he 0,congrFun he 1,congrFun he 2⟩
      · rintro ⟨ha,hb,hc⟩
        funext i
        fin_cases i
        · exact ha
        · exact hb
        · exact hc
    unfold Y u
    by_cases ha : tail a = w 0
    · by_cases hb : tail b = w 1
      · by_cases hc : tail c = w 2
        · rw [ite_eq_left (ht.mpr ⟨ha,hb,hc⟩),ite_eq_left ha,ite_eq_left hb,ite_eq_left hc,one_mul,one_mul,one_mul]
          unfold slice pull
          congr 1
          funext i
          fin_cases i
          · change a = Fin.append (head a) (w 0)
            rw [← ha]
            exact Fin.append_castAdd_natAdd.symm
          · change b = Fin.append (head b) (w 1)
            rw [← hb]
            exact Fin.append_castAdd_natAdd.symm
          · change c = Fin.append (head c) (w 2)
            rw [← hc]
            exact Fin.append_castAdd_natAdd.symm
        · simp [ht,hc]
      · simp [ht,hb]
    · simp [ht,ha]
  have hb := value_sum_le φ Finset.univ Y R (fun w _ => hY w)
  rwa [hs, Finset.card_univ, card_words (legs I), Nat.cast_pow] at hb

end SpechtRankExponents.Net
