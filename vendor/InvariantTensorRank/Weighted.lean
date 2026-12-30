module

public import InvariantTensorRank.Gauss
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

@[expose] public section
noncomputable section
namespace InvariantTensorRank
open MvPolynomial
open scoped Classical

variable {R Γ σ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation R Γ) (c : Γ)

def weighted (p : MvPolynomial σ R) : Γ :=
  (insert 0 p.support).sup' (Finset.insert_nonempty ..)
    fun i => v (p.coeff i) * c^i.degree

theorem le_weighted (p : MvPolynomial σ R) (i : σ →₀ ℕ) :
    v (p.coeff i) * c ^ i.degree ≤ weighted v c p := by
  by_cases hi : i ∈ p.support
  · exact Finset.le_sup' (fun j => v (p.coeff j) * c ^ j.degree)
      (Finset.mem_insert_of_mem hi)
  rw [notMem_support_iff.mp hi,map_zero,zero_mul]
  exact zero_le

theorem weighted_le {p : MvPolynomial σ R} {B : Γ}
    (h : ∀ i, v (p.coeff i) * c ^ i.degree ≤ B) : weighted v c p ≤ B :=
  Finset.sup'_le _ _ (fun i _ => h i)

theorem weighted_min (p : MvPolynomial σ R) (m : MonomialOrder σ)
    (hp : weighted v c p ≠ 0) :
    ∃ i, weighted v c p = v (p.coeff i) * c^i.degree ∧
      ∀ j, m.toSyn j < m.toSyn i → v (p.coeff j) * c^j.degree < weighted v c p := by
  let T := insert (0 : σ →₀ ℕ) p.support
  let W := fun i => v (p.coeff i) * c^i.degree
  let S := T.filter fun i => weighted v c p = W i
  have hs : S.Nonempty := by
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' (s := T) (Finset.insert_nonempty ..) W
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
  obtain ⟨i,hi,hle⟩ := Finset.exists_min_image S m.toSyn hs
  refine ⟨i,(Finset.mem_filter.mp hi).2,fun j hj => lt_of_le_of_ne (le_weighted ..) ?_⟩
  intro h
  have hj' : j ∈ p.support := by
    by_contra h'
    rw [notMem_support_iff.mp h',map_zero,zero_mul] at h
    exact hp h.symm
  exact (not_lt_of_ge (hle j (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hj',h.symm⟩))) hj

theorem weighted_C (x : R) : weighted v c (C x : MvPolynomial σ R) = v x := by
  refine le_antisymm (weighted_le _ _ fun i => ?_) ?_
  · rw [coeff_C]
    split_ifs with hi
    · subst i; simp
    simp
  simpa using le_weighted v c (C x : MvPolynomial σ R) 0

theorem weighted_add (p q : MvPolynomial σ R) :
    weighted v c (p + q) ≤ max (weighted v c p) (weighted v c q) := by
  apply weighted_le
  intro i
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  refine (mul_le_mul_of_nonneg_right (v.map_add _ _) zero_le).trans ?_
  rcases le_total (v (p.coeff i)) (v (q.coeff i)) with h | h
  · rw [max_eq_right h]; exact le_max_of_le_right (le_weighted ..)
  · rw [max_eq_left h]; exact le_max_of_le_left (le_weighted ..)

theorem weighted_mul [Fintype σ] (hc : 0 < c) (p q : MvPolynomial σ R) :
    weighted v c (p * q) = weighted v c p * weighted v c q := by
  let : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  let m := MonomialOrder.lex (σ := σ)
  have term (a b : σ →₀ ℕ) :
      v (p.coeff a * q.coeff b) * c ^ (a + b).degree =
      (v (p.coeff a) * c ^ a.degree) * (v (q.coeff b) * c ^ b.degree) := by
    rw [map_mul,map_add,pow_add,mul_mul_mul_comm]
  apply le_antisymm
  · apply weighted_le
    intro k
    rw [coeff_mul]
    let F := Finset.antidiagonal k
    have hF : F.Nonempty := ⟨(k,0), by simp [F]⟩
    obtain ⟨⟨a,b⟩, hab, hmax⟩ := Finset.exists_max_image F
      (fun x => v (p.coeff x.1 * q.coeff x.2)) hF
    refine (mul_le_mul_of_nonneg_right (v.map_sum_le hmax) zero_le).trans ?_
    change v (p.coeff a * q.coeff b) * c ^ k.degree ≤ _
    have eq : a + b = k := Finset.mem_antidiagonal.mp hab
    rw [← eq,term]
    exact mul_le_mul' (le_weighted ..) (le_weighted ..)
  · by_cases hp : weighted v c p = 0
    · rw [hp,zero_mul]; exact zero_le
    by_cases hq : weighted v c q = 0
    · rw [hq,mul_zero]; exact zero_le
    obtain ⟨i,hi,hi'⟩ := weighted_min v c p m hp
    obtain ⟨j,hj,hj'⟩ := weighted_min v c q m hq
    apply le_trans _ (le_weighted v c (p*q) (i+j))
    rw [coeff_mul,v.map_sum_eq_of_lt (j := (i,j)) (by simp)]
    · rw [hi,hj]; exact (term i j).symm.le
    rintro ⟨a,b⟩ hab
    simp only [Finset.mem_sdiff,Finset.mem_antidiagonal,Finset.mem_singleton,Prod.mk.injEq] at hab
    change v (p.coeff a * q.coeff b) < v (p.coeff i * q.coeff j)
    apply lt_of_mul_lt_mul_right _ (pow_pos hc (i+j).degree).le
    rw [term i j,← hab.1,term a b,← hi,← hj]
    by_cases ha : m.toSyn a < m.toSyn i
    · exact (mul_le_mul_of_nonneg_left (le_weighted _ _ _ _) zero_le).trans_lt
        (mul_lt_mul_of_pos_right (hi' a ha) (zero_lt_iff.mpr hq))
    have hb : m.toSyn b < m.toSyn j := by
      have he := congrArg m.toSyn hab.1
      rw [map_add,map_add] at he
      have hia : m.toSyn i < m.toSyn a := (le_of_not_gt ha).lt_of_ne fun h => by
        have hai := m.toSyn.injective h.symm
        exact hab.2 ⟨hai,add_left_cancel (hai ▸ hab.1)⟩
      exact lt_of_add_lt_add_left ((add_lt_add_left hia (m.toSyn b)).trans_eq he)
    exact (mul_le_mul_of_nonneg_right (le_weighted _ _ _ _) zero_le).trans_lt
      (mul_lt_mul_of_pos_left (hj' b hb) (zero_lt_iff.mpr hp))

def weightedValuation [Fintype σ] (hc : 0 < c) : Valuation (MvPolynomial σ R) Γ where
  toFun := weighted v c
  map_zero' := by simpa using weighted_C (σ := σ) v c 0
  map_one' := by simpa using weighted_C (σ := σ) v c 1
  map_mul' := weighted_mul v c hc
  map_add_le_max' := weighted_add v c

end InvariantTensorRank
