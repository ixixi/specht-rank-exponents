module

public import InvariantTensorRank.Rational

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Tensor

universe u
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {I : ι → Type*} [∀ i, Fintype (I i)]

def rationalSpan (K : Type*) [Field K] [CharZero K] (S : Finset ((∀ i, I i) → ℚ)) :
    Submodule K ((∀ i, I i) → K) :=
  Submodule.span K ((fun Y => algebraMap ℚ K ∘ Y) '' (S : Set ((∀ i, I i) → ℚ)))

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)] in
theorem rationalSpan_mono (K : Type*) [Field K] [CharZero K]
    {S T : Finset ((∀ i, I i) → ℚ)} (h : S ⊆ T) : rationalSpan K S ≤ rationalSpan K T :=
  Submodule.span_mono (Set.image_mono (fun _ hx => h hx))

theorem rank_in_span (K : Type*) [Field K] [CharZero K]
    (S : Finset ((∀ i, I i) → ℚ)) (h : ∀ Y ∈ S, rank Y = 1)
    {X : (∀ i, I i) → K} (hx : X ∈ rationalSpan K S) : rank X ≤ S.card := by
  classical
  let f := fun Y : (∀ i, I i) → ℚ => algebraMap ℚ K ∘ Y
  have hs : X ∈ Submodule.span K (S.image f : Set _) := by rw [Finset.coe_image]; exact hx
  obtain ⟨c,_,rfl⟩ := Submodule.mem_span_finset.mp hs
  refine (rank_sum _ _).trans (le_trans ?_ (Finset.card_image_le (s := S) (f := f)))
  simpa only [smul_eq_mul, mul_one] using
    (Finset.sum_le_card_nsmul (S.image f) (fun Y => rank (c Y • Y)) 1 (by
      intro Y hY
      obtain ⟨Z,hZ,rfl⟩ := Finset.mem_image.mp hY
      exact (rank_smul _ _).trans ((rank_extend _ _).trans_eq (h Z hZ))))

theorem pure_cover (X : (∀ i, I i) → ℚ) :
    ∃ S : Finset ((∀ i, I i) → ℚ), S.card ≤ rank X ∧ (∀ Y ∈ S, rank Y = 1) ∧
      ∀ (K : Type u) [Field K] [CharZero K], algebraMap ℚ K ∘ X ∈ rationalSpan K S := by
  classical
  obtain ⟨a,v,hv⟩ := rank_spec X
  let T : Fin (rank X) → (∀ i, I i) → ℚ := fun j x => a j * ∏ i, v j i (x i)
  let S := (Finset.univ.image T).filter (· ≠ 0)
  have hcard : S.card ≤ rank X := (Finset.card_filter_le _ _).trans
    (Finset.card_image_le.trans (by simp))
  refine ⟨S,hcard,?_,fun K _ _ => ?_⟩
  · intro Y hY
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hY
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
    apply le_antisymm _ (Nat.one_le_iff_ne_zero.mpr (mt (rank_zero_iff _).mp hn))
    exact rank_le ⟨fun _ => a j,fun _ => v j,fun x => by simp [T]⟩
  · have he : algebraMap ℚ K ∘ X = ∑ j, algebraMap ℚ K ∘ T j := by
      ext x; simp only [Finset.sum_apply, Function.comp_apply, hv, T, map_sum]
    rw [he]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hzero : T j = 0
    · rw [hzero]
      have hz : algebraMap ℚ K ∘ (0 : (∀ i, I i) → ℚ) = 0 := by ext; simp
      rw [hz]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨T j, Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem T (Finset.mem_univ _), hzero⟩,rfl⟩

theorem row_cover {r : ℕ} (X : Fin r → (∀ i, I i) → ℚ) {R : ℝ}
    (h : ∀ j, (rank (X j) : ℝ) ≤ R) :
    ∃ S : Finset ((∀ i, I i) → ℚ), (S.card : ℝ) ≤ r * R ∧ (∀ Y ∈ S, rank Y = 1) ∧
      ∀ (K : Type u) [Field K] [CharZero K] (j : Fin r),
        algebraMap ℚ K ∘ X j ∈ rationalSpan K S := by
  classical
  choose T hT h1 hs using fun j => pure_cover.{u} (X j)
  refine ⟨Finset.univ.biUnion T,?_,?_,fun K _ _ j => ?_⟩
  · refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    simpa using (Finset.sum_le_card_nsmul Finset.univ (fun j => ((T j).card : ℝ)) R
      (fun j _ => (Nat.cast_le.mpr (hT j)).trans (h j)))
  · intro Y hY
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hY
    exact h1 _ _ hj
  · exact rationalSpan_mono K (show T j ⊆ Finset.univ.biUnion T from
      fun _ hy => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hy⟩) (hs j K)

end Tensor

universe u
open Tensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def profileCount (I : ι → Type*) [∀ i, Fintype (I i)] (N : ℕ) : ℕ :=
  (Fintype.card (∀ i, I i) + N - 1).choose N

/-- For fixed N and u, the finite set of rational rank-one tensors works
unchanged for all input fields of characteristic zero. -/
theorem generators (I : ι → Type*) [∀ i, Fintype (I i)] {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ v : ℝ, 1 ≤ v →
      ∃ S : Finset ((∀ i, Fin N → I i) → ℚ),
        (S.card : ℝ) ≤ (profileCount I N : ℝ)^2 * 2 ^ (ε * N) * v ∧
        (∀ Y ∈ S, rank Y = 1) ∧
        ∀ (K : Type u) [Field K] [CharZero K] (X : (∀ i, Fin N → I i) → K),
          Invariant X → asymptoticRank X ≤ v → X ∈ rationalSpan K S := by
  classical
  obtain ⟨k,hk⟩ := point ℚ I (show 0 < ε / 2 by positivity)
  refine ⟨max 1 k,fun N hN v hv => ?_⟩
  obtain ⟨hn,hkN⟩ := max_le_iff.mp hN
  let w := (2 : ℝ) ^ (ε / 2 * N)
  have hn' : 0 < N := hn
  have hw : 1 < w := Real.one_lt_rpow (by norm_num) (by positivity)
  have hz : v < w*v := lt_mul_of_one_lt_left (by positivity) hw
  obtain ⟨r,p,A,hr,hA,he⟩ := rational_rows.{u} (AlgebraicClosure ℚ) (positions I N)
    (hv.trans hz.le)
  let P := Fintype.card (Sym (∀ i, I i) N)
  let Y := fun j => A j ∘ positions I N
  have hy (j : Fin r) : (rank (Y j) : ℝ) ≤ w * (P * (w*v)) :=
    (hk N hkN _ (invariant_table (A j))).trans (mul_le_mul_of_nonneg_left (hA j) (by positivity))
  obtain ⟨S,hS,h1,hs⟩ := row_cover.{u} Y hy
  refine ⟨S,hS.trans ?_,h1,fun K _ _ X hX ha => ?_⟩
  · have ep : profileCount I N = P := (Word.profile_card _ _).symm
    rw [ep, show (2 : ℝ) ^ (ε * N) = w*w from by
      unfold w; rw [← Real.rpow_add (by norm_num)]; congr 1; ring]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity)).trans_eq (by
      change (P : ℝ) * (w * (P * (w*v))) = _
      ring)
  · have hentry : asymptoticRank (entries X ∘ positions I N) < w*v := by
      rw [table_entries hX]; exact ha.trans_lt hz
    have hsum : X = ∑ j, entries X (p j) • (algebraMap ℚ K ∘ Y j) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Y]
      exact (congrFun (table_entries hX).symm x).trans (he K _ hentry _)
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hs K j)

end InvariantTensorRank
