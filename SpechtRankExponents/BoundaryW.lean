module
public import SpechtRankExponents.BoundaryWFormula

/-! A restriction from a balanced partition to a partial partition.
The auxiliary partition can be contracted to a nonzero scalar. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Finset Real
open SpechtRankSeparation.BoundaryWork SpechtRankSeparation.Pools
open SpechtRankSeparation.Split
open scoped Classical

namespace SpechtRankExponents.Block

variable {N t a l : ℕ}

theorem W_pad (h : N ≤ 3*a) (t : ℕ) :
    ∃ L : Harmonic N t → Harmonic (3*a) t,
      ∀ x y z, Q (3*a) t t t (L x) (L y) (L z) = Q N t t t x y z := by
  let e := (finCongr (by omega : 3*a = N+(3*a-N))).trans finSumFinEquiv.symm
  let u := vac (3*a-N)
  have hv : part u.val u.val u.val = 1 := by
    unfold part
    rw [sum_eq_single_of_mem ∅ (mem_univ _)]
    · rw [sum_eq_single_of_mem ∅ (mem_univ _)]
      · rw [sum_eq_single_of_mem ∅ (mem_univ _)]
        · simp [u,vac,separate]
        · intro c _ hc
          simp [u,vac,hc]
      · intro b _ hb
        simp [u,vac,hb]
    · intro a _ ha
      simp [u,vac,ha]
  refine ⟨fun x => join e rfl x u,?_⟩
  intro x y z
  exact (part_prod e x.val y.val z.val u.val u.val u.val).trans (by rw [hv,mul_one]; rfl)

theorem W_restore (hl : l ≤ a)
    (x y z : Harmonic (3*a) (a-l)) (u v w : Harmonic (3*l) l) :
    W (a+l) (liftPair rfl hl le_rfl (x,u))
        (liftPair rfl hl le_rfl (y,v)) (liftPair rfl hl le_rfl (z,w)) =
      ((3*l).factorial : ℂ) * Q (3*a) (a-l) (a-l) (a-l) x y z * W l u v w := by
  rw [← restore,component,raises_aux x y z (by omega),
    show 3*a-(a-l+(a-l)+(a-l))=3*l by omega,show l+l+l=3*l by omega,
    Nat.descFactorial_self]

theorem W_transfer (h : N ≤ 3*a) (hl : l ≤ a) :
    ∃ L : Harmonic N (a-l) → Harmonic (3*(a+l)) (a+l),
      ∀ x y z, W (a+l) (L x) (L y) (L z) =
        ((3*l).factorial : ℂ) * (-12)^l * Q N (a-l) (a-l) (a-l) x y z := by
  obtain ⟨P,hP⟩ := W_pad h (a-l)
  obtain ⟨u,hu⟩ := W_eval l
  refine ⟨fun x => liftPair rfl hl le_rfl (P x,u),?_⟩
  intro x y z
  rw [W_restore hl,hu,hP]
  ring

theorem W_price (φ : Point) (h : 3*(a-l) ≤ N) (ha : N ≤ 3*a) (hl : l ≤ a) :
    φ.price N (a-l) (harmonicJet N (a-l) (some (-1/4)) 0) ≤
      φ.price (3*(a+l)) (a+l) (harmonicJet (3*(a+l)) (a+l) (some (-1/4)) 0) := by
  obtain ⟨L,hL⟩ := W_transfer ha hl
  let c : ℂ := ((3*l).factorial : ℂ) * (-12)^l * 2^(a-l)
  have hc : c ≠ 0 := mul_ne_zero
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
      (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ (by norm_num))
  have hh := ((φ.realizes (harmonicJet N (a-l) (some (-1/4)) 0)).smul hc)
  have hh' : φ.AtLeast (W (a+l)) (φ.price N (a-l) (harmonicJet N (a-l) (some (-1/4)) 0)) := by
    apply hh.restrict L L L
    intro x y z
    rw [hL,W_jet h]
    exact mul_assoc _ _ _
  apply hh'.le
  change φ.AtMost (Q _ _ _ _) _
  have he : Q (3*(a+l)) (a+l) (a+l) (a+l) = fun x y z =>
      2^(a+l) * harmonicJet (3*(a+l)) (a+l) (some (-1/4)) 0 x y z := by
    funext x y z
    exact W_jet le_rfl x y z
  rw [he]
  have hm : φ.AtMost (harmonicJet (3*(a+l)) (a+l) (some (-1/4)) 0)
      (φ.price (3*(a+l)) (a+l) (harmonicJet (3*(a+l)) (a+l) (some (-1/4)) 0)) := φ.price_upper
  intro I J K _ _ _ x y z
  exact Point.AtMost.smul (φ := φ) (f := harmonicJet (3*(a+l)) (a+l) (some (-1/4)) 0) hm ((2:ℂ)^(a+l)) x y z

theorem eval_W_le (φ : Point) {N t a : ℕ} (h : 3*t ≤ N) (ha : N ≤ 3*a) :
    jetLog φ N t (some (-1/4)) 0 ≤ jetLog φ (3*(2*a-t)) (2*a-t) (some (-1/4)) 0 := by
  let l := a-t
  have hl : l ≤ a := Nat.sub_le _ _
  have he : a-l = t := by unfold l; omega
  have hp := W_price (l := l) φ (by omega) ha hl
  rw [he,show a+l=2*a-t by unfold l; omega] at hp
  have hpos := zero_lt_one.trans_le (jet_one_le φ h (some (-1/4)) (Nat.zero_le _))
  exact (logb_le_logb (by norm_num : (1:ℝ) < 2) hpos (hpos.trans_le hp)).mpr hp

end SpechtRankExponents.Block
