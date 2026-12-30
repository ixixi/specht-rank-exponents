module
public import SpechtRankExponents.EndpointFrame

/-! One residual evaluation controls each short initial segment,
up to a binomial factor and the length of the segment. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Finset Real
open scoped Classical
namespace SpechtRankExponents.Block

variable {N t k : ℕ} {p : P1}

theorem short_curve (N : ℕ) (hp : p ≠ some 0) (hk : k ≤ t/2) :
    ∃ (q w : ℂ) (f : ℕ → ℕ),
      initialSpan (fun i => curveJet N t q w (f i)) k = initialSpan (harmonicJet N t p) k ∧
      ∀ i ≤ k, f i ≤ 2*k+1 ∧ f i ≤ t ∧
        curveValue N (t-f i) q w = harmonicJet N (t-f i) p 0 ∧
        (p ≠ none ∨ (t-f i)%2 = 0) := by
  cases p with
  | some w =>
    refine ⟨1,w,id,curve_span N (fun h => hp (congrArg some h)) hk,?_⟩
    intro i hi
    exact ⟨by simp; omega,by simp; omega,curveValue_finite _ _ _,.inl (by simp)⟩
  | none =>
    refine ⟨0,1,fun i => t%2+2*i,?_,?_⟩
    · simp only [curveJet_infty]
    intro i hi
    have ht : (t-(t%2+2*i))%2 = 0 := by omega
    exact ⟨by dsimp; omega,by dsimp; omega,curveValue_infty N ht,.inr ht⟩

theorem endpoint_bound (φ : Point) (hN : 3*t ≤ N) (hp : p ≠ some 0) (hk : k ≤ t/2) :
    ∃ j ≤ 2*k+1, j ≤ t ∧
      headLog φ N t p k ≤ logb 2 ((k:ℝ)+1) + logb 2 (N.choose j) + headLog φ N (t-j) p 0 ∧
      (p ≠ none ∨ (t-j)%2 = 0) := by
  obtain ⟨q,w,f,hspan,hf⟩ := short_curve N hp hk
  let Y := fun i => curveJet N t q w (f i)
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty
    (fun i : Fin (k+1) => φ.price N t (Y i))
  have hy : initialPrice (φ.price N t) Y k = φ.price N t (Y i) := hi
  obtain ⟨hj,ht,he,hp'⟩ := hf i (Nat.lt_succ_iff.mp i.isLt)
  refine ⟨f i,hj,ht,?_,hp'⟩
  have h := harmonic_price_compare φ hspan.ge
  rw [hy,Nat.cast_add,Nat.cast_one] at h
  have hc := (curveJet_price (t := t) φ p N (f i) he).trans
    (mul_le_mul_of_nonneg_left (price_le_initialPrice _ _ (le_refl 0)) (by positivity))
  have hl := h.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  have hn : (0:ℝ) < N.choose (f i) := by
    exact_mod_cast Nat.choose_pos (show f i ≤ N by omega)
  have hr := zero_lt_one.trans_le (head_one_le φ (N := N) (t := t-f i) (by omega) p 0)
  have hlog := (logb_le_logb (by norm_num : (1:ℝ)<2)
    (zero_lt_one.trans_le (head_one_le φ hN p k)) (mul_pos (by positivity) (mul_pos hn hr))).mpr hl
  rw [logb_mul (by positivity) (by positivity),logb_mul hn.ne' hr.ne',← add_assoc] at hlog
  exact hlog

end SpechtRankExponents.Block
