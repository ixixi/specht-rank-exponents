module
public import SpechtRankExponents.BlockPrices

/-! Transferring the finite power estimate and the evaluation at a point. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Finset Polynomial Module Real
open scoped Classical

namespace SpechtRankExponents.Block

variable {N t m n d r s h j i k : ℕ}

theorem coefficient_price (φ : Point) (hN : N = m*n+r) (ht : t = m*(2*d)+s)
    (hr : 3*s ≤ r) (p : P1) (hj : j ≤ s/2) (h : ℕ) :
    φ.val (powerCoefficient (jetArray n d p) m h) ≤
      (s/2+1 : ℕ) * φ.price N t (harmonicJet N t p (h+j)) := by
  obtain ⟨L,M,R,he⟩ := extract hN ht hr p hj h
  let B := finBasis ℂ (Harmonic n (2*d))
  let F := fun (i : Fin (s/2+1)) (x y z : Fin m → Index n (2*d)) =>
    harmonicJet N t p (h+j) (L i (B ∘ x)) (M i (B ∘ y)) (R i (B ∘ z))
  have hx : powerCoefficient (jetArray n d p) m h =
      fun x y z => ∑ i, F i x y z := by
    funext x y z
    exact (repeated_coeff p (B ∘ x) (B ∘ y) (B ∘ z) h).symm.trans
      (he (B ∘ x) (B ∘ y) (B ∘ z))
  rw [hx]
  refine (φ.sum_le F).trans ?_
  have hv (i : Fin (s/2+1)) : φ.val (F i) ≤ φ.price N t (harmonicJet N t p (h+j)) :=
    φ.price_upper (fun x => L i (B ∘ x)) (fun y => M i (B ∘ y)) (fun z => R i (B ∘ z))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := univ) (fun i _ => hv i)

/-- At order zero, a single monomial whose value at p is one suffices. -/
theorem one_pin (hr : 3*s ≤ r) (p : P1) :
    ∃ u v w : Harmonic r s, (binary (localU p) (localV p) u v w).coeff 0 = 1 := by
  cases p with
  | some z =>
    obtain ⟨u,v,w,h⟩ := pin_binary hr (j := 0) (by omega) 1
    exact ⟨u,v,w,by simp [h,localU]⟩
  | none =>
    obtain ⟨u,v,w,h⟩ := pin_binary hr (j := s/2) (by omega) 1
    exact ⟨u,v,w,by simp [h,localV]⟩

theorem eval_price (φ : Point) (hN : N = m*n+r) (ht : t = m*(2*d)+s)
    (hr : 3*s ≤ r) (p : P1) :
    φ.price n (2*d) (harmonicJet n (2*d) p 0) ^ m ≤
      φ.price N t (harmonicJet N t p 0) := by
  obtain ⟨B,hB⟩ := repeated hN ht
  obtain ⟨u,v,w,hu⟩ := one_pin hr p
  let E := finBasis ℂ (Harmonic n (2*d))
  change φ.val (jetArray n d p 0) ^ m ≤ _
  rw [← φ.pow_val]
  let L (x : Fin m → Index n (2*d)) := B (E ∘ x) u
  let M (y : Fin m → Index n (2*d)) := B (E ∘ y) v
  let R (z : Fin m → Index n (2*d)) := B (E ∘ z) w
  have hx : Point.powArray (jetArray n d p 0) m =
      fun x y z => harmonicJet N t p 0 (L x) (M y) (R z) := by
    funext x y z
    change (∏ a, harmonicJet n (2*d) p 0 ((E ∘ x) a) ((E ∘ y) a) ((E ∘ z) a)) =
      harmonicJet N t p 0 (B (E ∘ x) u) (B (E ∘ y) v) (B (E ∘ z) w)
    unfold harmonicJet
    simp_rw [← binary_coeff]
    rw [hB]
    rw [coeff_zero_eq_eval_zero] at hu
    simp_rw [coeff_zero_eq_eval_zero]
    rw [eval_mul, hu, mul_one, eval_prod]
  rw [hx]
  exact φ.price_upper L M R

theorem eval_log (φ : Point) (hN : N = m*n+r) (ht : t = m*(2*d)+s)
    (hr : 3*s ≤ r) (hn : 6*d ≤ n) (p : P1) :
    m * jetLog φ n (2*d) p 0 ≤ jetLog φ N t p 0 := by
  have hpos := zero_lt_one.trans_le (jet_one_le φ (t := 2*d) (N := n) (by omega) p
    (Nat.zero_le _))
  have hm := pow_pos hpos m
  have h := eval_price φ hN ht hr p
  simpa only [logb_pow,jetLog] using
    (logb_le_logb (by norm_num : (1:ℝ)<2) hm (hm.trans_le h)).mpr h

/-- Input from the coefficient window estimate, with no choice of a centre
in the conclusion. -/
theorem window_log (φ : Point) (hNt : 3*t ≤ N) (p : P1) (hN : N = m*n+r)
    (ht : t = m*(2*d)+s) (hr : 3*s ≤ r) (hs : 2*d ≤ s/2)
    (hk : m*i+d ≤ k) (hk' : k ≤ t/2) (hl : m*i ≤ h+d) (hu : h ≤ m*i+d)
    (hw : m * (jetLog φ n (2*d) p i - logb 2 (d+1)) ≤
      logb 2 (φ.val (powerCoefficient (jetArray n d p) m h))) :
    m * (jetLog φ n (2*d) p i - logb 2 (d+1)) ≤
      headLog φ N t p k + logb 2 ((t/2:ℕ)+1) := by
  let j := m*i+d-h
  have hj : j ≤ s/2 := by unfold j; omega
  have hjk : h+j ≤ k := by unfold j; omega
  have hcost := coefficient_price φ hN ht hr p hj h
  have hc := jet_one_le φ hNt p (hjk.trans hk')
  have ht' : (↑(s/2+1:ℕ):ℝ) ≤ (t/2:ℕ)+1 := by exact_mod_cast (show s/2+1 ≤ t/2+1 by omega)
  have hi := price_le_initialPrice (φ.price N t) (harmonicJet N t p) hjk
  have hle := hcost.trans (mul_le_mul ht' hi (zero_le_one.trans hc) (by positivity))
  have hpos := zero_lt_one.trans_le (head_one_le φ hNt p k)
  have hp : (0:ℝ) < (t/2:ℕ)+1 := by positivity
  rcases (φ.nonneg (powerCoefficient (jetArray n d p) m h)).eq_or_lt with hz | hz
  · rw [← hz, logb_zero] at hw
    exact hw.trans (add_nonneg (logb_nonneg (by norm_num) (head_one_le φ hNt p k))
      (logb_nonneg (by norm_num) (by simp)))
  have hlog := (logb_le_logb (by norm_num : (1:ℝ)<2) hz (mul_pos hp hpos)).mpr hle
  rw [logb_mul hp.ne' hpos.ne',add_comm] at hlog
  exact hw.trans hlog

end SpechtRankExponents.Block
