module

public import SpechtRankExponents.NetGrid
public import InvariantTensorRank.Point

/-! One-sided finite approximation of normalized spectral values. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation InvariantTensorRank InvariantTensorRank.Tensor
open Filter Topology Real
namespace SpechtRankExponents.Net

variable {Ω : Type*} [TopologicalSpace Ω] {Φ : Ω → Point} {ε : ℝ}

/-- A single neighborhood and size threshold work for every input. -/
theorem local_compare (hc : Pointwise Φ) (x : Ω) (I : Type) [Fintype I] (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ᶠ y in 𝓝 x, ∀ N : ℕ, N₀ ≤ N →
      ∀ X : Array (Fin N → I), Invariant X →
        value (Φ y) X ≤ (2 : ℝ) ^ (ε * N) * value (Φ x) X := by
  let u := (2 : ℝ) ^ (ε / 6)
  have hu : 1 < u := Real.one_lt_rpow (by norm_num) (by positivity)
  obtain ⟨h,C,_,hb⟩ := local_growth hc x I hu
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C hu
  refine ⟨max k h,?_⟩
  filter_upwards [hb] with y hy
  intro N hN X hX
  obtain ⟨hkN,hhN⟩ := max_le_iff.mp hN
  refine (hy N hhN X hX).trans (mul_le_mul_of_nonneg_right ?_ (value_nonneg _ _))
  calc
    _ ≤ u ^ N * (u ^ 5) ^ N := mul_le_mul_of_nonneg_right
      (hk.le.trans (pow_le_pow_right₀ hu.le hkN)) (by positivity)
    _ = (u ^ 6) ^ N := by rw [← mul_pow, pow_succ' u 5]
    _ = (2 : ℝ) ^ (ε * N) := by
      unfold u
      rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_mul_natCast (by norm_num)]
      congr 1
      push_cast
      ring

theorem normalized_compare {a b : ℝ} {N : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hN : 0 < N) (h : a ≤ (2 : ℝ) ^ (ε * N) * b) :
    logb 2 a / N ≤ logb 2 b / N + ε := by
  have hL := (Real.logb_le_logb (b := 2) (by norm_num) ha (by positivity)).mpr h
  rw [Real.logb_mul (by positivity) hb.ne', Real.logb_rpow (by norm_num) (by norm_num)] at hL
  rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity),add_comm]
  exact hL

/-- The finite set and the threshold are chosen before the point to be
approximated. The selected member then works simultaneously for every
sufficiently large length and every nonzero invariant. -/
theorem one_sided [CompactSpace Ω] (hc : Pointwise Φ) (I : Type) [Fintype I] (hε : 0 < ε) :
    ∃ (S : Finset Ω) (M : ℕ), ∀ y : Ω, ∃ x ∈ S, ∀ N : ℕ, M ≤ N →
      ∀ X : Array (Fin N → I), Invariant X → X ≠ 0 →
        logb 2 (value (Φ y) X) / N ≤ logb 2 (value (Φ x) X) / N + ε := by
  choose n hn using fun x => local_compare hc x I hε
  let U := fun x => {y | ∀ N : ℕ, n x ≤ N → ∀ X : Array (Fin N → I), Invariant X →
    value (Φ y) X ≤ (2 : ℝ) ^ (ε * N) * value (Φ x) X}
  obtain ⟨S,_,hs⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => hn x)
  refine ⟨S,S.sup n + 1,?_⟩
  intro y
  obtain ⟨x,hx,hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  refine ⟨x,hx,?_⟩
  intro N hN X hX hne
  have hn' : n x ≤ S.sup n := Finset.le_sup hx
  exact normalized_compare (zero_lt_one.trans_le (one_le_value _ hne))
    (zero_lt_one.trans_le (one_le_value _ hne)) (by omega) (hy N (by omega) X hX)

/-- A1's pointwise rank comparison in the same normalization. -/
theorem compare_rank (I : Type) [Fintype I] (hε : 0 < ε) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ X : Array (Fin N → I), Invariant X → X ≠ 0 →
      logb 2 (rank X) / N ≤ logb 2 (asymptoticRank X) / N + ε := by
  obtain ⟨M,hM⟩ := InvariantTensorRank.point ℂ (legs I) hε
  refine ⟨M+1,?_⟩
  intro N hN X hX hne
  have ha := zero_lt_one.trans_le (one_le_asymptotic hne)
  exact normalized_compare (ha.trans_le (asymptotic_le_rank _)) ha
    (by omega) (hM N (by omega) X hX)

end SpechtRankExponents.Net
