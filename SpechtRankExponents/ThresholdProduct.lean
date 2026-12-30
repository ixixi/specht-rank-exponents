module

public import SpechtRankExponents.Threshold

/-! Products with prescribed projective multiplicities. -/
@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace SpechtRankExponents

def centerProduct (S : Finset P1) (l : P1 → ℕ) : ℂ[X] :=
  ∏ p ∈ S, lineAt p ^ l p

theorem centerProduct_monic (S : Finset P1) (l : P1 → ℕ) : (centerProduct S l).Monic :=
  monic_prod_of_monic _ _ (fun p _ => lineAt_pow_monic p (l p))

theorem centerProduct_degree (S : Finset P1) (l : P1 → ℕ) :
    (centerProduct S l).natDegree ≤ ∑ p ∈ S, l p :=
  (natDegree_prod_le _ _).trans (sum_le_sum (fun p _ => lineAt_pow_degree p (l p)))

theorem ordAt_centerProduct (S : Finset P1) (l : P1 → ℕ) (p : P1) :
    ordAt (∑ q ∈ S, l q) (centerProduct S l) p = if p ∈ S then l p else 0 := by
  have hle (q : P1) (hq : q ∈ S) :
      l q ≤ ordAt (∑ x ∈ S, l x) (centerProduct S l) q := by
    have hs := add_sum_erase S l hq
    have hd : FormDvd (l q) (lineAt q ^ l q) (∑ x ∈ S, l x) (centerProduct S l) := by
      refine ⟨by omega,centerProduct (S.erase q) l,
        (centerProduct_degree _ _).trans (by omega),?_⟩
      exact (mul_prod_erase S (fun r => lineAt r ^ l r) hq).symm
    rw [← ordAt_lineAt_pow_self q (l q)] -- order on the pure power
    exact (formDvd_iff_ordAt hd.1 (lineAt_pow_monic q _).ne_zero
      (lineAt_pow_degree q _) (centerProduct_monic S l).ne_zero
      (centerProduct_degree S l)).mp hd q
  have hs := le_antisymm (sum_le_sum hle)
    (sum_ordAt_le (centerProduct_monic S l).ne_zero (centerProduct_degree S l) S)
  split
  · exact ((sum_eq_sum_iff_of_le hle).mp hs p ‹_›).symm
  · have hp := sum_ordAt_le (centerProduct_monic S l).ne_zero
      (centerProduct_degree S l) (insert p S)
    rw [sum_insert ‹p ∉ S›, ← hs] at hp
    omega

theorem centerProduct_centers_subset (S : Finset P1) (l : P1 → ℕ) :
    centers (∑ p ∈ S, l p) (centerProduct S l) ⊆ S := by
  intro p hp
  rw [mem_centers (centerProduct_monic S l).ne_zero,ordAt_centerProduct] at hp
  by_contra h
  simp [h] at hp

variable {D k : ℕ} {f : ℂ[X]} {S : Finset P1} {l : P1 → ℕ}

/-- A single product is divisible by every form lying within the prescribed slots. -/
theorem formDvd_centerProduct (hf : f ≠ 0) (hfk : f.natDegree ≤ k)
    (hs : centers k f ⊆ S) (hl : ∀ p ∈ centers k f, ordAt k f p ≤ l p) :
    FormDvd k f (∑ p ∈ S, l p) (centerProduct S l) := by
  have hk := (sum_ordAt hfk).symm.le.trans
    ((sum_le_sum hl).trans (sum_le_sum_of_subset hs))
  apply (formDvd_iff_ordAt hk hf hfk (centerProduct_monic S l).ne_zero
    (centerProduct_degree S l)).mpr
  intro p
  by_cases hp : p ∈ centers k f
  · rw [ordAt_centerProduct,ite_eq_left (hs hp)]
    exact hl p hp
  rw [mem_centers hf] at hp
  omega

/-- Finitely many projective centres and a degree bound give finitely many
monic representatives, retaining the formal degree. -/
theorem finite_monic_bounded (D : ℕ) (S : Finset P1) :
    {x : ℕ × ℂ[X] | x.1 ≤ D ∧ x.2.Monic ∧ x.2.natDegree ≤ x.1 ∧
      centers x.1 x.2 ⊆ S}.Finite := by
  let encode := fun x : ℕ × ℂ[X] =>
    (x.1, fun p : S => (⟨min (ordAt x.1 x.2 p) D, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (D+1)))
  apply Set.Finite.of_injOn (f := encode) _ _ ((Set.finite_Iic D).prod
    (Set.finite_univ : (Set.univ : Set (↥S → Fin (D+1))).Finite))
  · rintro ⟨k,f⟩ ⟨hk,_,_,_⟩
    exact ⟨hk,Set.mem_univ _⟩
  · rintro ⟨k,f⟩ ⟨hk,hf,hfk,hs⟩ ⟨j,u⟩ ⟨hj,hu,huj,_⟩ he
    change k ≤ D at hk
    change j ≤ D at hj
    have h : k = j := congrArg Prod.fst he
    subst j
    change f.Monic at hf
    change u.Monic at hu
    change f.natDegree ≤ k at hfk
    change u.natDegree ≤ k at huj
    suffices FormDvd k f k u by rw [this.eq_of_monic hf hu]
    apply (formDvd_iff_ordAt le_rfl hf.ne_zero hfk hu.ne_zero huj).mpr
    intro p
    by_cases hp : p ∈ centers k f
    · have he' : min (ordAt k f p) D = min (ordAt k u p) D :=
        congrArg (fun v : ℕ × (↥S → Fin (D+1)) => (v.2 ⟨p,hs hp⟩).val) he
      rw [min_eq_left ((ordAt_le_degree hf.ne_zero hfk p).trans hk),
          min_eq_left ((ordAt_le_degree hu.ne_zero huj p).trans hk)] at he'
      exact he'.le
    rw [mem_centers hf.ne_zero] at hp
    omega

end SpechtRankExponents
