module
public import SpechtRankExponents.BlockFour
public import SpechtRankExponents.BlockTransfer

/-! Multiplication by a local unit and a power of the local parameter. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation SpechtRankSeparation.Split Finset Module Polynomial Real
open scoped Classical
namespace SpechtRankExponents.Block

variable {N t n r k j : ℕ}

/-- Recover all first k+1 terms from one restriction of the larger series. -/
theorem shift_price (φ : Point) (p : P1)
    (L M R : Harmonic n r → Harmonic N t) (f : ℂ[X]) (hf : f.coeff 0 ≠ 0)
    (he : ∀ x y z, binary (localU p) (localV p) (L x) (M y) (R z) =
      binary (localU p) (localV p) x y z * f * X^j) (k : ℕ) :
    initialPrice (φ.price n r) (harmonicJet n r p) k ≤
      (k+1:ℕ) * initialPrice (φ.price N t) (harmonicJet N t p) (k+j) := by
  let Y : ℕ → CForm n r :=
    fun i x y z => harmonicJet N t p (i+j) (L x) (M y) (R z)
  have htri : initialSpan Y k = initialSpan (harmonicJet n r p) k := by
    apply initialSpan_triangular (fun i l => f.coeff (i-l))
    · intro i _
      simpa using hf
    intro i _
    funext x y z
    simp only [Y,harmonicJet,← binary_coeff,he,coeff_mul_X_pow]
    simp only [binary_coeff,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  refine (harmonic_price_compare φ htri.ge).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (initialPrice_le_iff _).mpr ?_
  intro i hi
  let B := finBasis ℂ (Harmonic n r)
  have hle : φ.price n r (Y i) ≤ φ.price N t (harmonicJet N t p (i+j)) :=
    φ.price_upper (L ∘ B) (M ∘ B) (R ∘ B)
  exact hle.trans (price_le_initialPrice _ _ (Nat.add_le_add_right hi j))

theorem shift_log (φ : Point) (p : P1) (hn : 3*r ≤ n) (hN : 3*t ≤ N)
    (L M R : Harmonic n r → Harmonic N t) (f : ℂ[X]) (hf : f.coeff 0 ≠ 0)
    (he : ∀ x y z, binary (localU p) (localV p) (L x) (M y) (R z) =
      binary (localU p) (localV p) x y z * f * X^j) (k : ℕ) :
    headLog φ n r p k ≤ logb 2 (k+1) + headLog φ N t p (k+j) := by
  have hp := zero_lt_one.trans_le (head_one_le φ hn p k)
  have hq := zero_lt_one.trans_le (head_one_le φ hN p (k+j))
  have ht : (0:ℝ) < ↑(k+1:ℕ) := by positivity
  have h := (logb_le_logb (by norm_num : (1:ℝ) < 2) hp (mul_pos ht hq)).mpr
    (shift_price φ p L M R f hf he k)
  rw [logb_mul ht.ne' hq.ne',Nat.cast_add,Nat.cast_one] at h
  exact h

theorem face_log (φ : Point) (p : P1) (hn : 3*r ≤ n)
    (l : ℕ) (hN : N = 4*l+n) (ht : t = 2*l+r) (hs : 3*t ≤ N) (k : ℕ) :
    ∃ j ≤ l, (p ≠ some (-1/4) → j = 0) ∧
      headLog φ n r p k ≤ logb 2 (k+1) + headLog φ N t p (k+j) := by
  obtain ⟨B,hB⟩ := repeated (m := l) (n := 4) (d := 1) (N := N) (r := n)
    (s := r) (t := t) (by omega) (by omega)
  obtain ⟨j,f,hj,hw,hf,he⟩ := face_factor p l
  let L := B (fun _ => four)
  refine ⟨j,hj,hw,shift_log φ p hn hs L L L f hf ?_ k⟩
  intro x y z
  unfold L
  rw [hB, prod_const,card_univ,Fintype.card_fin,he]
  ring

/-- The odd degree on the left costs one order at infinity, zero elsewhere. -/
theorem padding_log (φ : Point) (p : P1) (hn : 3*r ≤ n) {u v : ℕ}
    (hu : u ≤ 1) (hv : 3*u ≤ v) (hN : N = n+v) (ht : t = r+u) (k : ℕ) :
    ∃ j ≤ t/2-r/2, (p ≠ none → j = 0) ∧
      headLog φ n r p k ≤ logb 2 (k+1) + headLog φ N t p (k+j) := by
  let e := (finCongr hN).trans finSumFinEquiv.symm
  obtain ⟨a,b,c,h⟩ := pin_binary hv (j := 0) (by omega) 1
  have haux (j : ℕ) (hj : (localU p)^(t/2-r/2) = X^j) :
      headLog φ n r p k ≤ logb 2 (k+1) + headLog φ N t p (k+j) := by
    apply shift_log φ p hn (by omega) (fun x => join e ht x a) (fun x => join e ht x b)
      (fun x => join e ht x c) 1 (by simp)
    intro x y z
    rw [binary_join,h,show u/2=0 by omega,Nat.add_zero,hj]
    simp [mul_comm]
  cases p with
  | some z => exact ⟨0,by omega,fun _ => rfl,haux 0 (by simp [localU])⟩
  | none => exact ⟨_,by omega,fun hh => (hh rfl).elim,haux _ rfl⟩

end SpechtRankExponents.Block
