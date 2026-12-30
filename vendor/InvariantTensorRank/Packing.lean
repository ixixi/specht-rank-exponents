module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section
/-! A finite-dimensional packing argument at one common multiple of finitely
many degrees. No Hilbert polynomial, limit or uniform starting degree is needed. -/

open Module MvPolynomial
noncomputable section

namespace InvariantTensorRank

variable {K σ ι : Type*} [Field K] [Fintype σ]

/-- Dimension of the space of polynomials with each exponent at most `D`. -/
theorem box_finrank (K σ : Type*) [Field K] [Fintype σ] (D : ℕ) :
    finrank K (restrictDegree σ K D) = (D + 1) ^ Fintype.card σ := by
  classical
  let e : ↥{f : σ →₀ ℕ | ∀ i, f i ≤ D} ≃ (σ → Fin (D + 1)) :=
    { toFun := fun f i => ⟨f.val i, Nat.lt_succ_of_le (f.property i)⟩
      invFun := fun g => ⟨Finsupp.equivFunOnFinite.symm (fun i => (g i).val),
        fun i => Nat.le_of_lt_succ (g i).isLt⟩
      left_inv := by intro f; ext i; rfl
      right_inv := by intro g; ext i; rfl }
  let := Fintype.ofEquiv _ e.symm
  unfold restrictDegree
  rw [finrank_eq_card_basis (basisRestrictSupport K _), Fintype.card_congr e,
    Fintype.card_fun, Fintype.card_fin]

/-- Multiply an entire box of test polynomials by one large power. -/
def packet (g : MvPolynomial σ K) (s q D : ℕ) : Submodule K (MvPolynomial σ K) :=
  (restrictDegree σ K D).map (LinearMap.mulLeft K (g ^ (q * D / s)))

theorem packet_finrank {g : MvPolynomial σ K} (hg : g ≠ 0) (s q D : ℕ) :
    finrank K (packet g s q D) = (D + 1) ^ Fintype.card σ := by
  have hi : Function.Injective (LinearMap.mulLeft K (g ^ (q * D / s))) :=
    fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ hg) h
  exact (Submodule.equivMapOfInjective _ hi (restrictDegree σ K D)).finrank_eq.symm.trans
    (box_finrank K σ D)

omit [Fintype σ] in
theorem packet_le {g : MvPolynomial σ K} {s : ℕ} (hg : g.totalDegree ≤ s) (q D : ℕ) :
    packet g s q D ≤ restrictDegree σ K ((q + 1) * D) := by
  rintro _ ⟨p, hp, rfl⟩
  change g ^ (q * D / s) * p ∈ _
  change p ∈ restrictDegree σ K D at hp
  rw [mem_restrictDegree] at hp ⊢
  intro a ha i
  have hi : degreeOf i p ≤ D := degreeOf_le_iff.mpr fun m hm => hp m hm i
  have h : degreeOf i (g ^ (q * D / s)) ≤ q * D :=
    (degreeOf_pow_le ..).trans ((Nat.mul_le_mul_left _
      ((degreeOf_le_totalDegree g i).trans hg)).trans (Nat.div_mul_le_self _ _))
  rw [add_mul, one_mul]
  exact degreeOf_le_iff.mp ((degreeOf_mul_le ..).trans (Nat.add_le_add h hi)) a ha

/-- The span for a finite list at a single scale. -/
def packets (f : ι → MvPolynomial σ K) (s : ι → ℕ) (q D : ℕ) (F : Finset ι) :=
  ⨆ i ∈ F, packet (f i) (s i) q D

omit [Fintype σ] in
theorem packets_le (f : ι → MvPolynomial σ K) (s : ι → ℕ)
    (hs : ∀ i, (f i).totalDegree ≤ s i) (q D : ℕ) (F : Finset ι) :
    packets f s q D F ≤ restrictDegree σ K ((q + 1) * D) :=
  iSup_le fun i => iSup_le fun _ => packet_le (hs i) q D

/-- A failure that supplies a disjoint packet cannot persist. Each step may impose
a new divisibility constraint on the scale. -/
theorem finite_packing (f : ι → MvPolynomial σ K) (s : ι → ℕ)
    (hf : ∀ i, f i ≠ 0) (hs : ∀ i, (f i).totalDegree ≤ s i)
    (q : ℕ) (done : Finset ι → Prop)
    (step : ∀ F, ¬ done F → ∃ i m, 0 < m ∧ ∀ D, 0 < D → m ∣ D →
      Disjoint (packets f s q D F) (packet (f i) (s i) q D)) :
    ∃ F, done F := by
  classical
  by_contra! h
  have many (n : ℕ) : ∃ (F : Finset ι) (m : ℕ), 0 < m ∧ ∀ D, 0 < D → m ∣ D →
      n * (D + 1) ^ Fintype.card σ ≤ finrank K (packets f s q D F) := by
    induction n with
    | zero => exact ⟨∅, 1, by decide, fun _ _ _ => by simp⟩
    | succ n ih =>
      obtain ⟨F, m, hm, hF⟩ := ih
      obtain ⟨i, a, ha, hi⟩ := step F (h F)
      refine ⟨insert i F, m * a, Nat.mul_pos hm ha, ?_⟩
      intro D hD hd
      have old := hF D hD (dvd_trans (dvd_mul_right m a) hd)
      have sep := hi D hD (dvd_trans (dvd_mul_left a m) hd)
      have := Submodule.finiteDimensional_of_le (packets_le f s hs q D F)
      have := Submodule.finiteDimensional_of_le (packet_le (hs i) q D)
      have rank := Submodule.finrank_sup_add_finrank_inf_eq
        (packets f s q D F) (packet (f i) (s i) q D)
      rw [sep.eq_bot, finrank_bot, add_zero, packet_finrank (hf i)] at rank
      have ins : packets f s q D (insert i F) =
          packets f s q D F ⊔ packet (f i) (s i) q D := by
        simp only [packets, Finset.mem_insert, iSup_or, iSup_iSup_eq_left, iSup_sup_eq]
        exact sup_comm _ _
      rw [ins, rank, Nat.succ_mul]
      exact Nat.add_le_add_right old _
  obtain ⟨F, D, hD, hF⟩ := many ((q + 1) ^ Fintype.card σ + 1)
  have count := (hF D hD dvd_rfl).trans
    (Submodule.finrank_mono (packets_le f s hs q D F))
  rw [box_finrank] at count
  have bound : ((q + 1) * D + 1) ^ Fintype.card σ ≤
      (q + 1) ^ Fintype.card σ * (D + 1) ^ Fintype.card σ := by
    rw [← mul_pow]
    apply Nat.pow_le_pow_left
    rw [mul_add, mul_one]
    omega
  have := count.trans bound
  exact (Nat.not_succ_le_self _) (Nat.le_of_mul_le_mul_right this
    (pow_pos (Nat.succ_pos _) _))

end InvariantTensorRank
