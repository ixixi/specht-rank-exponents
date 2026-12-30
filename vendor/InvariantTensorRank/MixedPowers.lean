module

public import InvariantTensorRank.Descent

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Tensor

variable {K ι J : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype J]
variable {I : ι → Type*} [∀ i, Fintype (I i)] {n : ℕ}

theorem rank_pointwise_prod (X : J → (∀ i, I i) → K) :
    rank (fun x => ∏ j, X j x) ≤ ∏ j, rank (X j) := by
  classical
  choose a u hu using fun j => rank_spec (X j)
  have h := rank_le (of_family (fun x => ∏ j, X j x)
    (fun f : ∀ j, Fin (rank (X j)) => ∏ j, a j (f j))
    (fun f i x => ∏ j, u j (f j) i x) (by
      intro x
      simp only [hu]
      rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun f _ => by
        rw [Finset.prod_mul_distrib, Finset.prod_comm (f := fun j i => u j (f j) i (x i))]))
  simpa only [Fintype.card_pi, Fintype.card_fin] using h

def mixedTerm (X : J → (∀ i, I i) → K) (f : Fin n → J) :
    (∀ i, Fin n → I i) → K := fun x => ∏ t, X (f t) fun i => x i t

theorem rank_mixed [DecidableEq J] (X : J → (∀ i, I i) → K) (f : Fin n → J) :
    rank (mixedTerm X f) ≤ ∏ j, rank (power (X j) (Fintype.card {t // f t = j})) := by
  let e (j : J) := (Fintype.equivFin {t // f t = j}).symm
  let Y (j : J) := pull (power (X j) (Fintype.card {t // f t = j}))
    (J := fun i => Fin n → I i) (fun _ x t => x (e j t).val)
  have he : mixedTerm X f = (fun x => ∏ j, Y j x) := by
    funext x
    unfold mixedTerm
    rw [← Fintype.prod_fiberwise f]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Equiv.prod_comp (e j)]
    unfold Y pull power
    exact Finset.prod_congr rfl fun t _ => by rw [(e j t).property]
  rw [he]
  exact (rank_pointwise_prod Y).trans (Finset.prod_le_prod (fun j _ => rank_pull _ _))

theorem asymptotic_smul (X : (∀ i, I i) → K) (c : K) :
    asymptoticRank (c • X) ≤ asymptoticRank X := by
  refine ciInf_mono (root_bdd _) fun n => Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  have he : power (c • X) (n+1) = c ^ (n+1) • power X (n+1) := by
    ext x; simp [power, Finset.prod_mul_distrib]
  rw [he]
  exact Nat.cast_le.mpr (rank_smul _ _)

/-- The strict sublevel is convenient because the constant for each
term can then be chosen at the same rate. -/
theorem asymptotic_sum (X : J → (∀ i, I i) → K) {z : ℝ} (hz : 1 ≤ z)
    (h : ∀ j, asymptoticRank (X j) < z) :
    asymptoticRank (∑ j, X j) ≤ Fintype.card J * z := by
  classical
  choose C hC hpow using fun j => geometric (X j) hz (h j)
  refine le_of_all_powers (C := ∏ j, C j) (by positivity) fun n hn => ?_
  have hm (f : Fin n → J) : (rank (mixedTerm X f) : ℝ) ≤ (∏ j, C j) * z ^ n := by
    refine (Nat.cast_le.mpr (rank_mixed X f)).trans ?_
    rw [Nat.cast_prod]
    have hs : ∑ j, Fintype.card {t // f t = j} = n := by
      simpa using Fintype.sum_fiberwise f (fun _ => (1 : ℕ))
    have hh := Finset.prod_le_prod₀ (s := Finset.univ) (by intros; positivity)
      (fun j _ => hpow j (Fintype.card {t // f t = j}))
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs] at hh
    exact hh
  have he : power (∑ j, X j) n = ∑ f : Fin n → J, mixedTerm X f := by
    ext x
    simp only [power, Finset.sum_apply, mixedTerm]
    rw [Fintype.prod_sum]
  refine (asymptotic_pow _ hn).trans ?_
  rw [he]
  refine (rank_sum_le _ _ _ (fun f _ => hm f)).trans ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_pow]
  exact le_of_eq (by ring)

end Tensor
end InvariantTensorRank
