module

public import SpechtRankExponents.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Euler Wronskians of binary forms in one chart. The Euler derivative
does not increase degree, so the chart at infinity needs no change of variables. -/
@[expose] public section
noncomputable section
open Polynomial Finset Matrix
open scoped Classical

namespace SpechtRankExponents

variable {n : ℕ}

/-- The r-th power of the Euler operator. -/
def eulerPow : ℕ → ℂ[X] →ₗ[ℂ] ℂ[X]
  | 0 => LinearMap.id
  | r+1 => ((LinearMap.mulLeft ℂ X).comp derivative).comp (eulerPow r)

theorem eulerPow_succ (r : ℕ) (f : ℂ[X]) :
    eulerPow (r+1) f = X * derivative (eulerPow r f) := rfl

theorem coeff_eulerPow (r : ℕ) (f : ℂ[X]) (j : ℕ) :
    (eulerPow r f).coeff j = f.coeff j * (j : ℂ) ^ r := by
  induction r with
  | zero => simp [eulerPow]
  | succ r ih =>
    rw [eulerPow_succ, pow_succ]
    cases j with
    | zero => simp
    | succ i => rw [coeff_X_mul, coeff_derivative, ih, Nat.cast_succ, mul_assoc]

theorem natDegree_eulerPow (r : ℕ) (f : ℂ[X]) :
    (eulerPow r f).natDegree ≤ f.natDegree := by
  by_contra! h
  have hne := ne_zero_of_natDegree_gt h
  have hc := coeff_eulerPow r f (eulerPow r f).natDegree
  rw [coeff_natDegree, coeff_eq_zero_of_natDegree_lt h, zero_mul] at hc
  exact leadingCoeff_ne_zero.mpr hne hc

theorem eulerPow_dvd {f A : ℂ[X]} {m : ℕ} (r : ℕ) (h : A ^ m ∣ f) :
    A ^ (m - r) ∣ eulerPow r f := by
  induction r with
  | zero => simpa [eulerPow] using h
  | succ r ih =>
    rw [eulerPow_succ, ← Nat.sub_sub]
    exact dvd_mul_of_dvd_right (pow_sub_dvd_iterate_derivative_of_pow_dvd 1 ih) X

/-- A Wronskian using powers of the Euler operator in successive rows. -/
def eulerMatrix (f : Fin n → ℂ[X]) : Matrix (Fin n) (Fin n) ℂ[X] :=
  Matrix.of fun i j => eulerPow i.val (f j)

def eulerWron (f : Fin n → ℂ[X]) : ℂ[X] := (eulerMatrix f).det

theorem eulerMatrix_apply (f : Fin n → ℂ[X]) (i j : Fin n) :
    eulerMatrix f i j = eulerPow i.val (f j) := rfl

theorem coeff_prod_at_sum {ι : Type*} (s : Finset ι) (p : ι → ℂ[X]) (d : ι → ℕ)
    (h : ∀ i ∈ s, (p i).natDegree ≤ d i) :
    (∏ i ∈ s, p i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (p i).coeff (d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, (p j).natDegree ≤ d j := fun j hj => h _ (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi, prod_insert hi,
      coeff_mul_add_eq_of_natDegree_le (h i (mem_insert_self _ _))
        ((natDegree_prod_le _ _).trans (sum_le_sum hs)), ih hs]

theorem eulerWron_top (f : Fin n → ℂ[X]) :
    (eulerWron f).coeff (∑ j, (f j).natDegree) =
      (∏ j, (f j).leadingCoeff) * (vandermonde (fun j => ((f j).natDegree : ℂ))).det := by
  rw [← det_transpose (vandermonde _), ← det_mul_row, eulerWron, det_apply, finsetSum_coeff, det_apply]
  apply sum_congr rfl
  intro σ _
  simp only [eulerMatrix_apply]
  rw [coeff_smul, coeff_prod_at_sum _ _ _ (fun i _ => natDegree_eulerPow (σ i).val (f i))]
  simp only [coeff_eulerPow, coeff_natDegree, of_apply,
    transpose_apply, vandermonde_apply]

theorem eulerWron_add_col (f : Fin n → ℂ[X]) {i j : Fin n} (hij : i ≠ j) (c : ℂ) :
    eulerWron (Function.update f i (f i + c • f j)) = eulerWron f := by
  unfold eulerWron
  rw [← det_updateCol_add_smul_self (eulerMatrix f) hij (C c)]
  congr 1
  ext r k : 2
  by_cases hk : k = i
  · subst k
    simp [eulerMatrix_apply, ← Polynomial.smul_eq_C_mul]
  · simp [eulerMatrix_apply, hk]

theorem eulerWron_replace_sum (f : Fin n → ℂ[X]) (i : Fin n) :
    eulerWron (Function.update f i (∑ j, f j)) = eulerWron f := by
  have h := det_updateCol_sum (eulerMatrix f) i (fun _ => 1)
  simp only [one_smul] at h
  unfold eulerWron
  rw [← h]
  congr 1
  ext r k : 2
  by_cases hk : k = i
  · subst k
    simp [eulerMatrix_apply]
  · simp [eulerMatrix_apply, hk]

theorem independent_add_col {f : Fin n → ℂ[X]} (hf : LinearIndependent ℂ f)
    {i j : Fin n} (hij : i ≠ j) (c : ℂ) :
    LinearIndependent ℂ (Function.update f i (f i + c • f j)) := by
  let a := fun k : Fin n => if k = i then c else 0
  have h : a j = 0 := ite_eq_right hij.symm
  have hu : Function.update f i (f i + c • f j) = f + (a · • f j) := by
    ext k : 1
    by_cases hk : k = i <;> simp [a,hk]
  rw [hu]
  exact (linearIndependent_add_smul_iff h).mpr hf

/-- Nonzero for an arbitrary independent list, by cancelling equal leading
degrees and then reading the Vandermonde determinant in the top coefficient. -/
theorem eulerWron_ne_zero (f : Fin n → ℂ[X]) (hf : LinearIndependent ℂ f) :
    eulerWron f ≠ 0 := by
  by_cases hd : Function.Injective (fun i => (f i).natDegree)
  · intro h0
    have htop := eulerWron_top f
    rw [h0, coeff_zero] at htop
    refine (mul_ne_zero (prod_ne_zero_iff.mpr (fun j _ =>
      leadingCoeff_ne_zero.mpr (hf.ne_zero j))) (det_vandermonde_ne_zero_iff.mpr ?_)) htop.symm
    intro i j h
    exact hd (Nat.cast_injective (R := ℂ) h)
  · unfold Function.Injective at hd
    push Not at hd
    obtain ⟨i,j,hdeg,hij⟩ := hd
    let c := -(f i).leadingCoeff / (f j).leadingCoeff
    let g := Function.update f i (f i + c • f j)
    have hg : LinearIndependent ℂ g := independent_add_col hf hij c
    have hgi : (g i).natDegree < (f i).natDegree := by
      have hle : (g i).natDegree ≤ (f i).natDegree := by
        rw [show g i = f i + c • f j by simp [g]]
        exact natDegree_add_le_of_degree_le le_rfl ((natDegree_smul_le c _).trans hdeg.ge)
      refine lt_of_le_of_ne hle ?_
      intro he
      apply leadingCoeff_ne_zero.mpr (hg.ne_zero i)
      rw [← coeff_natDegree, he, show g i = f i + c • f j by simp [g], coeff_add,
        coeff_natDegree, coeff_smul, hdeg, coeff_natDegree, smul_eq_mul]
      unfold c
      rw [div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr (hf.ne_zero j)),
        add_neg_cancel]
    have hlt : ∑ j, (g j).natDegree < ∑ j, (f j).natDegree := by
      refine sum_lt_sum ?_ ⟨i, mem_univ _, hgi⟩
      intro k _
      by_cases hk : k = i
      · exact hk.symm ▸ hgi.le
      · simp [g,hk]
    rw [← eulerWron_add_col f hij c]
    exact eulerWron_ne_zero g hg
termination_by ∑ j, (f j).natDegree

end SpechtRankExponents
