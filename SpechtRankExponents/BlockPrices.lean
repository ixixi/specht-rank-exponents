module
public import SpechtRankExponents.CoordinatePrice
public import SpechtRankExponents.BlockRepeat
public import SpechtRankExponents.FiniteCoefficients
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Spectral evaluation of the harmonic coefficient arrays. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Finset Polynomial Module Real
open scoped Classical

namespace SpechtRankExponents.Block

variable {N t n d k i : ℕ}

def jetLog (φ : Point) (N t : ℕ) (p : P1) (i : ℕ) :=
  logb 2 (φ.price N t (harmonicJet N t p i))

/-- Logarithmic block penalty, zero at order zero. -/
def fee (s : ℝ) (d : ℕ) := if s = 0 then 0 else logb 2 (d+1)

def headLog (φ : Point) (N t : ℕ) (p : P1) (k : ℕ) :=
  logb 2 (initialPrice (φ.price N t) (harmonicJet N t p) k)

theorem jet_independent (hN : 3*t ≤ N) (p : P1) (hk : k ≤ t/2) :
    LinearIndependent ℂ (fun i : Fin (k+1) => harmonicJet N t p i) := by
  let f : Fin (k+1) → Slot {p} (fun _ => k+1) :=
    fun i => ⟨⟨p, by simp⟩,i⟩
  have hf : Function.Injective f := by
    intro i j h
    exact eq_of_heq (Sigma.mk.inj h).2
  exact (spechtJets_independent (S := {p}) (l := fun _ => k+1) hN (by simpa)).comp f hf

theorem jet_one_le (φ : Point) (hN : 3*t ≤ N) (p : P1) (hi : i ≤ t/2) :
    1 ≤ φ.price N t (harmonicJet N t p i) := by
  have h : harmonicJet N t p i ≠ 0 :=
    (jet_independent hN p hi).ne_zero ⟨i,by omega⟩
  have hex : ∃ x y z, harmonicJet N t p i x y z ≠ 0 := by
    by_contra! h'
    exact h (funext fun x => funext fun y => funext fun z => h' x y z)
  obtain ⟨x,y,z,hxyz⟩ := hex
  exact (φ.nonzero (f := harmonicJet N t p i) hxyz).le φ.price_upper

theorem head_one_le (φ : Point) (hN : 3*t ≤ N) (p : P1) (k : ℕ) :
    1 ≤ initialPrice (φ.price N t) (harmonicJet N t p) k :=
  (jet_one_le φ hN p (Nat.zero_le _)).trans (price_le_initialPrice _ _ (Nat.zero_le k))

theorem jet_head (φ : Point) (hN : 3*t ≤ N) (p : P1) (hi : i ≤ k) (hk : k ≤ t/2) :
    jetLog φ N t p i ≤ headLog φ N t p k :=
  (logb_le_logb (by norm_num : (1:ℝ) < 2) (zero_lt_one.trans_le (jet_one_le φ hN p (hi.trans hk)))
    (zero_lt_one.trans_le (head_one_le φ hN p k))).mpr (price_le_initialPrice _ _ hi)

theorem head_realized (φ : Point) (N t : ℕ) (p : P1) (k : ℕ) :
    ∃ i ≤ k, headLog φ N t p k = jetLog φ N t p i := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty
    (fun i : Fin (k+1) => φ.price N t (harmonicJet N t p i))
  exact ⟨i,Nat.lt_succ_iff.mp i.isLt,congrArg (logb 2) hi⟩

theorem flag_sum_bound (hN : 3*t ≤ N) (hk : 2*k ≤ t) :
    flagSum N t k ≤ 2^N := by
  rw [← Nat.sum_range_choose]
  unfold flagSum
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (s := range (t+(k+1))) (t := range (N+1)) (range_mono (by omega))
    (fun i _ _ => Nat.zero_le (N.choose i)))
  rw [sum_range_add _ t (k+1)]
  exact Nat.le_add_left _ _

theorem price_flag_le (φ : Point) (N : ℕ) (hk : 2*k ≤ t) (c : ℕ → ℂ) :
    φ.price N t (T N t k c) ≤ (flagSum N t k : ℝ) := by
  obtain ⟨x,hx⟩ := cube_expansion (Bernoulli.triangle_all N t) hk c
  have h : φ.AtMost (T N t k c) (Fintype.card (Fin (flagSum N t k))) :=
    φ.decomposes (I := Fin (flagSum N t k)) (f := T N t k c) (fun i a => x i a) (fun i a => x i a) (fun i a => x i a) hx
  rw [Fintype.card_fin] at h
  exact (φ.realizes _).le h

theorem jet_bounds (φ : Point) (hN : 3*t ≤ N) (p : P1) (hi : i ≤ t/2) :
    0 ≤ jetLog φ N t p i ∧ jetLog φ N t p i ≤ N := by
  have hu := jet_one_le φ hN p hi
  refine ⟨logb_nonneg (by norm_num) hu, ?_⟩
  have h : φ.price N t (harmonicJet N t p i) ≤ (2:ℝ)^N := by
    refine (price_flag_le φ N (t := t) (k := t/2) (by omega) _).trans ?_
    exact_mod_cast flag_sum_bound hN (k := t/2) (by omega)
  have he := (logb_le_logb (by norm_num : (1:ℝ) < 2) (zero_lt_one.trans_le hu)
    (by positivity : (0:ℝ) < 2^N)).mpr h
  rw [logb_pow,show logb 2 2 = log 2 / log 2 by rfl,div_self (log_pos (by norm_num : (1:ℝ)<2)).ne',mul_one] at he
  exact he

abbrev Index (n t : ℕ) := Fin (finrank ℂ (Harmonic n t))

def jetArray (n d : ℕ) (p : P1) (i : Fin (d+1)) : Array3 (Index n (2*d)) :=
  let B := finBasis ℂ (Harmonic n (2*d))
  fun a b c => harmonicJet n (2*d) p i (B a) (B b) (B c)

theorem array_independent (hn : 6*d ≤ n) (p : P1) :
    LinearIndependent ℂ (jetArray n d p) := by
  let B := finBasis ℂ (Harmonic n (2*d))
  have hl := jet_independent (t := 2*d) (N := n) (by omega) p (k := d) (by omega)
  rw [Fintype.linearIndependent_iff] at hl ⊢
  intro g hg
  apply hl g
  funext x y z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,harmonicJet]
  simp_rw [Point.expand B x y z,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun a _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun b _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun c _ => ?_
  have hz := congrFun (congrFun (congrFun hg a) b) c
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,jetArray,harmonicJet] at hz
  simp_rw [mul_left_comm (g _)]
  rw [← mul_sum, hz, mul_zero]

end SpechtRankExponents.Block
