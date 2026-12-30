module

public import InvariantTensorRank.Weighted
public import InvariantTensorRank.Joint

@[expose] public section
noncomputable section
namespace InvariantTensorRank
open MvPolynomial
open scoped Classical

variable {K σ Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

theorem translation_zero (p : MvPolynomial σ K) :
    constantCoeff (taylor p) = p ∧ MvPolynomial.map constantCoeff (taylor p) = p := by
  have h : constantCoeff.comp (taylor (K := K) (σ := σ)) = RingHom.id _ := by
    apply ringHom_ext <;> intro <;> simp [taylor]
  have g : (MvPolynomial.map constantCoeff).comp (taylor (K := K) (σ := σ)) = RingHom.id _ := by
    apply ringHom_ext <;> intro <;> simp [taylor]
  exact ⟨DFunLike.congr_fun h p,DFunLike.congr_fun g p⟩

theorem top_translation (p : MvPolynomial σ K) (a : σ →₀ ℕ)
    (h : ∀ b ∈ p.support, b.degree ≤ a.degree) : (taylor p).coeff a = C (p.coeff a) := by
  have h0 : constantCoeff ((taylor p).coeff a) = p.coeff a :=
    (coeff_map constantCoeff _ _).symm.trans
      (congrArg (fun q : MvPolynomial σ K => q.coeff a) (translation_zero p).2)
  apply MvPolynomial.ext
  intro b
  rw [coeff_C]
  split_ifs with hb
  · subst b
    exact h0
  nth_rw 1 [p.as_sum]
  rw [map_sum,coeff_sum,coeff_sum]
  apply Finset.sum_eq_zero
  intro d hd
  by_contra hn
  have hj := joint_monomial d (p.coeff d) a b hn
  have := h d hd
  exact hb ((Finsupp.degree_eq_zero_iff b).mp (by omega)).symm

namespace Test
variable [Fintype σ] (V : Test σ K Γ)

def wide (c : Γ) (hc : 0 < c) : Valuation (MvPolynomial σ K) Γ :=
  (weightedValuation V.v c hc).comap taylor

theorem wide_le {c : Γ} (hc : 0 < c) (hc1 : c ≤ 1) (p : MvPolynomial σ K) :
    V.wide c hc p ≤ 1 := by
  apply weighted_le
  intro a
  exact (mul_le_of_le_one_right zero_le (pow_le_one₀ hc.le hc1)).trans (V.bounded _)

theorem le_wide {c : Γ} (hc : 0 < c) (p : MvPolynomial σ K) : V.v p ≤ V.wide c hc p := by
  have h := le_weighted V.v c (taylor p) 0
  rw [← constantCoeff_eq,(translation_zero p).1,map_zero,pow_zero,mul_one] at h
  exact h

theorem top_bound {c : Γ} (hc : 0 < c) (hc1 : c ≤ 1) {p : MvPolynomial σ K}
    {D : ℕ} (hp : p.totalDegree ≤ D) (hp0 : p ≠ 0) : c^D ≤ V.wide c hc p := by
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image p.support Finsupp.degree
    (support_nonempty.mpr hp0)
  have h := le_weighted V.v c (taylor p) a
  rw [top_translation p a hmax,V.constant (mem_support_iff.mp ha),one_mul] at h
  exact (pow_le_pow_of_le_one hc.le hc1 ((le_totalDegree ha).trans hp)).trans h

theorem wide_upper {r : Γ} (hr : 0 < r) (hr1 : r ≤ 1)
    {t A s : ℕ} (hA : 0 < A) {g : MvPolynomial σ K} (h : V.controls r t A g s) :
    V.wide (r ^ (t*A)) (pow_pos hr _) g ≤ r ^ (t*s) := by
  apply weighted_le
  intro a
  rw [Finsupp.degree_eq_sum,← pow_mul]
  let k := ∑ i, a i
  have le : k ≤ A * k := Nat.le_mul_of_pos_left _ hA
  by_cases ha : A * k ≤ s
  · refine (mul_le_mul_of_nonneg_right (h a ha) (pow_nonneg hr.le _)).trans ?_
    rw [← pow_add, mul_assoc t A, ← mul_add]
    apply pow_le_pow_of_le_one hr.le hr1
    exact Nat.mul_le_mul_left t (show s ≤ s - k + A * k by omega)
  · refine (mul_le_of_le_one_left (pow_nonneg hr.le _) (V.bounded _)).trans ?_
    rw [mul_assoc t A]
    exact pow_le_pow_of_le_one hr.le hr1 (Nat.mul_le_mul_left t (le_of_not_ge ha))

def wideBall {c : Γ} (hc : 0 < c) (hc1 : c ≤ 1) (b : Γ) : Submodule K (MvPolynomial σ K) where
  carrier := {p | V.wide c hc p ≤ b}
  add_mem' := fun {p q} hp hq => ((V.wide c hc).map_add p q).trans (max_le hp hq)
  zero_mem' := by change V.wide c hc 0 ≤ _; rw [map_zero];exact zero_le
  smul_mem' := by
    intro a p hp
    change V.wide c hc (a • p) ≤ _
    rw [smul_eq_C_mul,map_mul]
    exact (mul_le_of_le_one_left zero_le (V.wide_le hc hc1 _)).trans hp

end Test
end InvariantTensorRank
