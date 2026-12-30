module
public import SpechtRankExponents.LimitEven

/-! A finite exceptional set for every strict sublevel of the upper envelope. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Finset Real Filter Topology
open scoped Classical
namespace SpechtRankExponents.Block

variable {α x y : ℝ} {n d i : ℕ} {φ : Point} {p : P1}

def low (φ : Point) (n d : ℕ) (p : P1) (i : ℕ) : Set P1 :=
  {q | jetLog φ n (2*d) q 0 < jetLog φ n (2*d) p i - fee 1 d}

theorem low_card (hn : 6*d ≤ n) (hi : i ≤ d)
    {S : Finset P1} (hS : ↑S ⊆ low φ n d p i) : S.card ≠ d+1 := by
  intro hcard
  have hN : 3*(2*d) ≤ n := by omega
  let H := fun q => φ.price n (2*d) (harmonicJet n (2*d) q 0)
  obtain ⟨q,hq,hmax⟩ := S.exists_max_image H (card_pos.mp (by omega))
  have hlen : ∑ _q ∈ S, (1:ℕ) = d+1 := by simpa using hcard
  have hspan := spechtJets_span (S := S) (l := fun _ => 1) (t := 2*d) n
    (jet (2*d/2) p i) (by omega)
  have h0 (a : Slot S (fun _ => 1)) : φ.price n (2*d)
      (spechtJets n (2*d) S (fun _ => 1) a) ≤ H q := by
    rcases a with ⟨a,j⟩
    rw [Subsingleton.elim j 0]
    exact hmax a a.2
  have ht := price_le_of_mem_span _ (harmonic_price_zero φ n (2*d)) (harmonic_price_add φ)
    (harmonic_price_smul φ) hspan h0
  rw [slot_card,hlen] at ht
  have hp := zero_lt_one.trans_le (jet_one_le φ hN p (i := i) (by omega))
  have hq' : 0 < H q := zero_lt_one.trans_le (jet_one_le φ hN q (Nat.zero_le _))
  have hlo := (logb_le_logb (by norm_num : (1:ℝ) < 2) hp
    (mul_pos (by positivity : (0:ℝ) < ↑(d+1:ℕ)) hq')).mpr ht
  rw [logb_mul (by positivity) hq'.ne',Nat.cast_add,Nat.cast_one] at hlo
  have hlow : jetLog φ n (2*d) q 0 < jetLog φ n (2*d) p i - fee 1 d := hS hq
  rw [fee,ite_eq_right one_ne_zero] at hlow
  change jetLog φ n (2*d) p i ≤ logb 2 (d+1) + jetLog φ n (2*d) q 0 at hlo
  linarith

theorem low_finite (φ : Point) (hn : 6*d ≤ n) (p : P1) (hi : i ≤ d) :
    (low φ n d p i).Finite := by
  by_contra h
  obtain ⟨S,hS,hcard⟩ := Set.Infinite.exists_subset_card_eq h (d+1)
  exact low_card hn hi hS hcard

theorem low_bound (φ : Point) (hn : 6*d ≤ n) (p : P1) (hi : i ≤ d) :
    (low_finite φ hn p hi).toFinset.card ≤ d := by
  by_contra! h
  obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h)
  exact low_card (φ := φ) (p := p) hn hi (fun _ hq => (Set.Finite.mem_toFinset _).mp
    (hS hq)) hcard

theorem Fits.eval (h : Fits α 1 n d i x) : Fits α 0 n d 0 x :=
  ⟨h.degree,h.stable,Nat.zero_le _,h.pos,h.count,h.spare,by simp⟩

theorem Fits.off_low (h : Fits α 1 n d i x) {q : P1} (hq : q ∉ low φ n d p i) :
    x * (jetLog φ n (2*d) p i - fee 1 d) ≤ envelope φ α q 0 := by
  apply le_trans _ (h.eval.score φ q)
  rw [fee,fee,ite_eq_left rfl,sub_zero]
  exact mul_le_mul_of_nonneg_left (not_lt.mp hq) h.pos.le

theorem finite_low_eval (φ : Point) (α : ℝ) (p : P1) (hy : y < envelope φ α p 1) :
    {q | envelope φ α q 0 ≤ y}.Finite := by
  obtain ⟨z,hz,hzy⟩ := (lt_csSup_iff (scores_bdd φ α p 1) (scores_nonempty φ α p 1)).mp hy
  rcases hz with rfl | ⟨n,d,i,x,h,rfl⟩
  · exact Set.finite_empty.subset (fun q hq =>
      False.elim (hzy.not_ge ((envelope_bounds φ α q 0).1.trans hq)))
  refine (low_finite φ h.stable p h.index).subset ?_
  intro q hq
  by_contra h'
  exact hzy.not_ge ((h.off_low h').trans hq)

end SpechtRankExponents.Block
