module

public import InvariantTensorRank.Tensor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Tensor

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable {I J : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]

def rootRank (X : (∀ i, I i) → K) (n : ℕ) : ℝ :=
  (rank (power X (n + 1)) : ℝ) ^ ((↑(n+1 : ℕ) : ℝ)⁻¹)

def asymptoticRank (X : (∀ i, I i) → K) : ℝ := ⨅ n : ℕ, rootRank X n

theorem root_nonneg (X : (∀ i, I i) → K) (n : ℕ) : 0 ≤ rootRank X n :=
  Real.rpow_nonneg (by positivity) _

theorem root_bdd (X : (∀ i, I i) → K) : BddBelow (Set.range (rootRank X)) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact root_nonneg X n⟩

theorem asymptotic_nonneg (X : (∀ i, I i) → K) : 0 ≤ asymptoticRank X :=
  le_ciInf (root_nonneg X)

theorem asymptotic_le_rank (X : (∀ i, I i) → K) : asymptoticRank X ≤ rank X := by
  refine ciInf_le_of_le (root_bdd X) 0 ?_
  simpa [rootRank] using rank_power X 1

theorem one_le_asymptotic {X : (∀ i, I i) → K} (hX : X ≠ 0) : 1 ≤ asymptoticRank X := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hX
  refine le_ciInf fun n => Real.one_le_rpow ?_ (by positivity)
  have h : power X (n+1) ≠ 0 := by
    intro h
    have hh := congrFun h (fun i _ => x i)
    simp [power, show X x ≠ 0 from hx] at hh
  have hp := Nat.one_le_iff_ne_zero.mpr (mt (rank_zero_iff _).mp h)
  exact_mod_cast hp

theorem asymptotic_pull (X : (∀ i, I i) → K) (f : ∀ i, J i → I i) :
    asymptoticRank (pull X f) ≤ asymptoticRank X := by
  refine ciInf_mono (root_bdd _) fun n => Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  exact Nat.cast_le.mpr (rank_pull (power X (n+1))
    (J := fun i => Fin (n+1) → J i) fun i x j => f i (x j))

theorem rank_power_mul (X : (∀ i, I i) → K) (m n : ℕ) :
    rank (power X (m * n)) ≤ rank (power X m) ^ n := by
  induction n with
  | zero => simpa using rank_power X 0
  | succ n ih =>
    rw [Nat.mul_succ, pow_succ]
    exact (rank_power_add _ _ _).trans (Nat.mul_le_mul_right _ ih)

/-- One good power controls every length by a single constant. -/
theorem geometric (X : (∀ i, I i) → K) {z : ℝ} (hz : 1 ≤ z) (h : asymptoticRank X < z) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (rank (power X n) : ℝ) ≤ C * z ^ n := by
  obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt h
  have hpow := pow_le_pow_left₀ (root_nonneg X k) hk.le (k+1)
  rw [rootRank, Real.rpow_inv_natCast_pow (by positivity) (by omega)] at hpow
  let B := (rank X : ℝ) + 1
  have hB : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  refine ⟨B ^ (k+1), one_le_pow₀ hB, fun n => ?_⟩
  let q := n / (k+1)
  let r := n % (k+1)
  have hr : r < k+1 := Nat.mod_lt _ (by omega)
  have he : r + (k+1)*q = n := Nat.mod_add_div _ _
  have htail : (rank (power X r) : ℝ) ≤ B ^ (k + 1) := calc
    _ ≤ (rank X : ℝ) ^ r := by exact_mod_cast rank_power X r
    _ ≤ B ^ r := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _
    _ ≤ B ^ (k + 1) := pow_le_pow_right₀ hB hr.le
  have hmain : (rank (power X ((k+1)*q)) : ℝ) ≤ z ^ n := calc
    _ ≤ (rank (power X (k+1)) : ℝ) ^ q := by exact_mod_cast rank_power_mul X (k+1) q
    _ ≤ (z ^ (k + 1)) ^ q := pow_le_pow_left₀ (by positivity) hpow _
    _ = z ^ ((k+1)*q) := (pow_mul _ _ _).symm
    _ ≤ z ^ n := pow_le_pow_right₀ hz (by omega)
  exact le_trans (Nat.cast_le.mpr (show rank (power X n) ≤ _ from
    he ▸ rank_power_add X r ((k+1)*q))) (by
      rw [Nat.cast_mul]
      exact mul_le_mul htail hmain (by positivity) (zero_le_one.trans (one_le_pow₀ hB)))

def Invariant {n : ℕ} (X : (∀ i, Fin n → I i) → K) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : ∀ i, Fin n → I i), X (fun i j => x i (σ j)) = X x

def slice {m n : ℕ} (X : (∀ i, Fin (m+n) → I i) → K) (w : ∀ i, Fin n → I i) :
    (∀ i, Fin m → I i) → K :=
  pull X fun i x => Fin.append x (w i)

theorem rank_slice {m n : ℕ} (X : (∀ i, Fin (m+n) → I i) → K)
    (w : ∀ i, Fin n → I i) : rank (slice X w) ≤ rank X := rank_pull _ _

theorem asymptotic_slice {m n : ℕ} (X : (∀ i, Fin (m+n) → I i) → K)
    (w : ∀ i, Fin n → I i) : asymptoticRank (slice X w) ≤ asymptoticRank X :=
  asymptotic_pull _ _

omit [Field K] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)] in
theorem invariant_slice {m n : ℕ} {X : (∀ i, Fin (m+n) → I i) → K}
    (h : Invariant X) (w : ∀ i, Fin n → I i) : Invariant (slice X w) := by
  intro σ x
  let τ := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr σ (Equiv.refl (Fin n))).trans finSumFinEquiv)
  change X (fun i => Fin.append (fun j => x i (σ j)) (w i)) =
    X (fun i => Fin.append (x i) (w i))
  refine Eq.trans ?_ (h τ (fun i => Fin.append (x i) (w i)))
  congr 1
  funext i j
  induction j using Fin.addCases with
  | left j => simp [τ]
  | right j => simp [τ]

end Tensor
end InvariantTensorRank
