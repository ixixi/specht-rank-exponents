module

public import SpechtRankExponents.Basic

/-! Finite annihilation tests. The formal degree k may exceed the degree of the chart. -/
@[expose] public section
noncomputable section
open Polynomial Finset
namespace SpechtRankExponents

variable {D k n : ℕ} {c : ℕ → ℂ} {g : ℂ[X]}

def pairMap (c : ℕ → ℂ) : ℂ[X] →ₗ[ℂ] ℂ :=
  Polynomial.lsum (fun i => LinearMap.mulRight ℂ (c i))

theorem pairMap_apply (c : ℕ → ℂ) (g : ℂ[X]) : pairMap c g = pair c g := rfl

theorem pair_range (c : ℕ → ℂ) (hg : g.natDegree ≤ k) :
    pair c g = ∑ i ∈ range (k+1), g.coeff i * c i :=
  g.sum_over_range' (f := fun i a => a * c i) (by simp) _ (Nat.lt_succ_of_le hg)

@[simp] theorem pair_X_pow (c : ℕ → ℂ) (i : ℕ) : pair c (X ^ i) = c i := by
  rw [pair_range c (natDegree_X_pow i).le]
  simp [coeff_X_pow, ite_mul]

@[simp] theorem pair_C_mul (c : ℕ → ℂ) (a : ℂ) (g : ℂ[X]) :
    pair c (C a * g) = a * pair c g := by
  rw [← smul_eq_C_mul]
  exact map_smul (pairMap c) _ _

theorem pair_sum {ι : Type*} (c : ℕ → ℂ) (s : Finset ι) (f : ι → ℂ[X]) :
    pair c (∑ i ∈ s, f i) = ∑ i ∈ s, pair c (f i) :=
  map_sum (pairMap c) _ _

theorem pair_mul_X_pow (c : ℕ → ℂ) (hg : g.natDegree ≤ k) (j : ℕ) :
    pair c (g * X ^ j) = ∑ i ∈ range (k+1), g.coeff i * c (i+j) := by
  conv_lhs => rw [g.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hg), Finset.sum_mul, pair_sum]
  simp only [mul_assoc, ← pow_add, pair_C_mul, pair_X_pow]

theorem annihilates_iff (hk : k ≤ D) (hg : g.natDegree ≤ k) :
    Annihilates D c k g ↔
      ∀ j ≤ D-k, ∑ i ∈ range (k+1), g.coeff i * c (i+j) = 0 := by
  constructor
  · intro h j hj
    rw [← pair_mul_X_pow _ hg]
    exact h.2.2 _ (by simpa)
  · intro h
    refine ⟨hk,hg,?_⟩
    intro Q hQ
    rw [Q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hQ), Finset.mul_sum, pair_sum]
    apply sum_eq_zero
    intro j hj
    rw [mul_left_comm, pair_C_mul, pair_mul_X_pow c hg, h j (by simpa using hj), mul_zero]

theorem annihilates_top (hg : g.natDegree ≤ D) :
    Annihilates D c D g ↔ pair c g = 0 := by
  rw [annihilates_iff le_rfl hg, pair_range c hg]
  simp

theorem Annihilates.of_dvd {a : ℕ} {f : ℂ[X]} (hf : Annihilates D c a f)
    (hd : FormDvd a f k g) (hk : k ≤ D) : Annihilates D c k g := by
  obtain ⟨ha,hf,h⟩ := hf
  obtain ⟨hak,q,hq,rfl⟩ := hd
  refine ⟨hk,natDegree_mul_le.trans (by omega),?_⟩
  intro Q hQ
  rw [mul_assoc]
  exact h _ (natDegree_mul_le.trans (by omega))

theorem exists_top_annihilator (c : ℕ → ℂ) (hD : 1 ≤ D) :
    ∃ g : ℂ[X], g ≠ 0 ∧ Annihilates D c D g := by
  by_cases hc : c 0 = 0
  · exact ⟨X^0, by simp, (annihilates_top (by simp)).mpr (by rw [pair_X_pow, hc])⟩
  let g : ℂ[X] := C (c 0) * X ^ 1 - C (c 1) * X ^ 0
  have hg : g.natDegree ≤ D := by
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans (by simpa))
      ((natDegree_C_mul_le _ _).trans (by simp))
  refine ⟨g,?_,(annihilates_top hg).mpr ?_⟩
  · intro he
    have he' := congrArg (fun p : ℂ[X] => p.coeff 1) he
    simp [g,hc] at he'
  · change pairMap c (_ - _) = _
    rw [map_sub, pairMap_apply, pairMap_apply, pair_C_mul, pair_C_mul,
      pair_X_pow, pair_X_pow, mul_comm, sub_self]

/-- The central coefficient functional in formal degree 2n. -/
def central (n j : ℕ) : ℂ := if j = n then 1 else 0

theorem pair_central (n : ℕ) (g : ℂ[X]) : pair (central n) g = g.coeff n := by
  rw [pair_range _ (le_max_left g.natDegree n)]
  simp [central, mul_ite]

/-- A nonzero coefficient in any position can be moved to the middle. -/
theorem central_obstruction (hk : k ≤ n) (ha : Annihilates (2*n) (central n) k g) :
    g = 0 := by
  ext i
  by_cases hi : i ≤ k
  · have h := ha.2.2 (X ^ (n-i)) (by rw [natDegree_X_pow]; omega)
    rw [pair_central, coeff_mul_X_pow', ite_eq_left (by omega), show n - (n-i) = i by omega] at h
    simpa using h
  · rw [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ha.2.1 (by omega))

theorem central_sharp (hk : k ≤ 2*n) :
    (∃ g : ℂ[X], g ≠ 0 ∧ Annihilates (2*n) (central n) k g) ↔ n < k := by
  constructor
  · rintro ⟨g,hg,ha⟩
    exact lt_of_not_ge fun h => hg (central_obstruction h ha)
  · intro h
    refine ⟨1,one_ne_zero,hk,by simp,?_⟩
    intro Q hQ
    rw [one_mul, pair_central]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

end SpechtRankExponents
