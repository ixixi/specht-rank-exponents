module
public import SpechtRankExponents.LimitScale
public import SpechtRankExponents.FiniteTransfer

/-! The block formula in the interior and on the exact face, with the
finite coefficient estimate applied to the actual harmonic basis. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Filter Topology Real
namespace SpechtRankExponents.Block

variable {α s : ℝ} {N t K D : ℕ → ℕ} {n k j : ℕ}

theorem window_at (φ : Point) (p : P1) : WindowAt φ p := by
  intro n d m _ hn hm i hi
  obtain ⟨h,_,hl,hr,hv⟩ := coefficient_transfer φ (jetArray n d p)
    (array_independent hn p) hm ⟨i,Nat.lt_succ_of_le hi⟩
  exact ⟨h,hl,hr,hv⟩

theorem Cut.even_limit (φ : Point) (p : P1)
    (h : Cut α s N (fun l => 2*D l) K)
    (hface : α = 1/3 → ∀ᶠ l in atTop, N l = 6*D l)
    (hzero : s = 0 → ∀ᶠ l in atTop, K l = 0) :
    Tendsto (fun l => headLog φ (N l) (2*D l) p (K l) / N l)
      atTop (𝓝 (envelope φ α p s)) := by
  have hh : half (fun l => 2*D l) = D := by funext l; change 2*D l/2 = D l; omega
  have h' := h.regime
  rw [hh] at h'
  exact h'.limit φ p (fun _ => window_at φ p) hface hzero

theorem Sizes.canonical_limit (φ : Point) (p : P1)
    (h : Sizes α N (fun l => 2*D l))
    (hface : α = 1/3 → ∀ l, N l = 6*D l) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun l => headLog φ (N l) (2*D l) p ⌊s*(D l:ℝ)⌋₊ / N l)
      atTop (𝓝 (envelope φ α p s)) := by
  have hc := h.floor_cut hs
  have hh (l : ℕ) : 2*D l/2 = D l := by omega
  simp only [hh] at hc
  apply hc.even_limit φ p (fun ha => Eventually.of_forall (hface ha))
  intro he
  simp [he]

theorem head_mono (φ : Point) {N t : ℕ} (hN : 3*t ≤ N)
    (p : P1) (hjk : j ≤ k) (hk : k ≤ t/2) :
    headLog φ N t p j ≤ headLog φ N t p k := by
  obtain ⟨i,hi,he⟩ := head_realized φ N t p j
  exact he.trans_le (jet_head φ hN p (hi.trans hjk) hk)

theorem full_compare (φ : Point) {N t : ℕ} (hN : 3*t ≤ N)
    (p q : P1) (hk : k ≤ t/2) :
    headLog φ N t p k ≤ logb 2 ((t/2:ℕ)+1) + headLog φ N t q (t/2) := by
  apply (head_mono φ hN p hk le_rfl).trans
  have hp := zero_lt_one.trans_le (head_one_le φ hN p (t/2))
  have hq := zero_lt_one.trans_le (head_one_le φ hN q (t/2))
  have ht : (0:ℝ) < ↑(t/2+1:ℕ) := by positivity
  have he := (logb_le_logb (by norm_num : (1:ℝ) < 2) hp
    (mul_pos ht hq)).mpr (harmonicJet_full_price φ N t p q)
  rw [logb_mul ht.ne' hq.ne', Nat.cast_add, Nat.cast_one] at he
  exact he

theorem envelope_mono (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) (p : P1) :
    MonotoneOn (envelope φ α p) (Set.Icc 0 1) := by
  obtain ⟨N,D,h,hface⟩ := canonical_sizes ha ha'
  intro s hs v hv hsv
  refine le_of_tendsto_of_tendsto (h.canonical_limit φ p hface hs)
    (h.canonical_limit φ p hface hv) ?_
  filter_upwards [h.valid,(h.floor_cut hv).index] with l hl hi
  have hh : 2*D l /2 = D l := by omega
  rw [hh] at hi
  refine div_le_div_of_nonneg_right (head_mono φ hl p
    (Nat.floor_mono (mul_le_mul_of_nonneg_right hsv (Nat.cast_nonneg _))) ?_) (by positivity)
  rw [hh]
  exact hi

theorem envelope_top (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) (p q : P1) :
    envelope φ α p 1 = envelope φ α q 1 := by
  obtain ⟨N,D,h,hface⟩ := canonical_sizes ha ha'
  have hh (l : ℕ) : 2*D l /2 = D l := by omega
  have hu (p : P1) : Tendsto (fun l => headLog φ (N l) (2*D l) p (D l) / N l)
      atTop (𝓝 (envelope φ α p 1)) := by
    simpa using h.canonical_limit φ p hface (s := 1) ⟨zero_le_one,le_rfl⟩
  suffices ∀ p q, envelope φ α p 1 ≤ envelope φ α q 1 from le_antisymm (this p q) (this q p)
  intro a b
  have hl := h.log_small.add (hu b)
  rw [zero_add] at hl
  refine le_of_tendsto_of_tendsto (hu a) hl ?_
  filter_upwards [h.valid] with l hv
  have he := full_compare φ hv a b (k := D l) (hh l).ge
  rw [hh] at he
  simpa only [hh,add_div] using div_le_div_of_nonneg_right he (Nat.cast_nonneg (N l))

end SpechtRankExponents.Block
