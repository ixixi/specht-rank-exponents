module
public import SpechtRankExponents.BlockPrices

/-! Mark a subset of the common intersection. Residual inputs are
extended by zero on sets meeting a marked vertex, so that the
ambient ground set stays fixed. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation SpechtRankSeparation.Split Finset
open scoped Classical
namespace SpechtRankExponents.Block

variable {N t j : ℕ}

abbrev Marks (N j : ℕ) := ↥((univ : Finset (Fin N)).powersetCard j)

def delete (S : Marks N j) (x : Harmonic N t) : Harmonic N (t-j) :=
  ⟨fun U => if Disjoint S.val U then x.val (S.val ∪ U) else 0, by
    constructor
    · intro U hu
      by_cases hd : Disjoint S.val U
      · simp only [hd,↓reduceIte]
        apply x.property.1
        rw [card_union_of_disjoint hd,(mem_powersetCard.mp S.property).2]
        omega
      · exact ite_eq_right hd
    · funext U
      simp only [down,disjoint_insert_right,union_insert,Pi.zero_apply]
      by_cases hd : Disjoint S.val U
      · simp only [hd,and_true,← sum_filter]
        rw [show Uᶜ.filter (fun i => i ∉ S.val) = (S.val ∪ U)ᶜ by ext; simp [and_comm]]
        exact congrFun x.property.2 (S.val ∪ U)
      · simp [hd]⟩

theorem delete_term (S : Marks N j) (x y z : Harmonic N t) (Z A B C : Finset (Fin N))
    (hd : Disjoint S.val Z) :
    term (delete S x) (delete S y) (delete S z) (Z,A,B,C) =
      term x y z (S.val ∪ Z,A,B,C) := by
  simp only [term,value,delete,disjoint_union_right,good,disjoint_union_left,hd,true_and,
    ← union_assoc]
  split_ifs <;> simp <;> tauto

theorem delete_F (S : Marks N j) (x y z : Harmonic N t) (i : ℕ) :
    F N (t-j) i (delete S x) (delete S y) (delete S z) =
      ∑ q : Quad N, if S.val ⊆ q.1 then (if index q = i then term x y z q else 0) else 0 := by
  rw [F_as_sum,← sum_filter (fun q : Quad N => S.val ⊆ q.1)]
  let f := fun q : Quad N => if index q = i then term (delete S x) (delete S y) (delete S z) q else 0
  let L := univ.filter (fun q : Quad N => Disjoint S.val q.1)
  have hs : ∑ q ∈ L, f q = ∑ q, f q := by
    refine sum_subset (filter_subset _ _) ?_
    rintro ⟨Z,A,B,C⟩ _ hq
    have hd : ¬Disjoint S.val Z := by simpa [L] using hq
    simp [f,term,value,delete,disjoint_union_right,hd]
  change ∑ q, f q = _
  rw [← hs]
  refine sum_bij' (fun q _ => (S.val ∪ q.1,q.2)) (fun q _ => (q.1 \ S.val,q.2))
    ?_ ?_ ?_ ?_ ?_
  · intro q _
    exact mem_filter.mpr ⟨mem_univ _,subset_union_left⟩
  · intro q _
    exact mem_filter.mpr ⟨mem_univ _,disjoint_sdiff⟩
  · intro q hq
    simp only [union_sdiff_cancel_left (mem_filter.mp hq).2]
  · intro q hq
    simp only [union_sdiff_of_subset (mem_filter.mp hq).2]
  · rintro ⟨Z,A,B,C⟩ hq
    have hd : Disjoint S.val Z := (mem_filter.mp hq).2
    simp only [f,index,delete_term S x y z Z A B C hd]
    rfl

theorem mark_count (Z : Finset (Fin N)) (j : ℕ) (c : ℂ) :
    (∑ S : Marks N j, if S.val ⊆ Z then c else 0) = (Z.card.choose j : ℂ)*c := by
  rw [← sum_subtype _ (fun _ => Iff.rfl) (fun S => if S ⊆ Z then c else 0),← sum_filter]
  have h : (univ.powersetCard j).filter (fun S => S ⊆ Z) = Z.powersetCard j := by
    ext S
    simp [mem_powersetCard,and_comm]
  rw [h,sum_const,card_powersetCard,nsmul_eq_mul]

theorem marked_F (x y z : Harmonic N t) (i j : ℕ) :
    (∑ S : Marks N j, F N (t-j) i (delete S x) (delete S y) (delete S z)) =
      ((t-2*i).choose j : ℂ) * F N t i x y z := by
  simp_rw [delete_F]
  rw [sum_comm,F_as_sum,mul_sum]
  apply sum_congr rfl
  rintro ⟨Z,A,B,C⟩ _
  rw [mark_count]
  by_cases hi : A.card = i
  · by_cases hg : good (Z,A,B,C)
    · by_cases hv : value x y z (Z,A,B,C) = 0
      · simp [term,hv]
      have h := (value_degree x y z Z A B C hg hv).1
      rw [show Z.card = t-2*i by omega]
    · simp [term,hg]
  · simp [index,hi]

end SpechtRankExponents.Block
