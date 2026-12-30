module

public import SpechtRankExponents.WronCircuit

/-! A direct-sum criterion for bounded multiples of projective binary forms. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents

variable {ι : Type*} {s : Finset ι} {k : ι → ℕ} {f Y : ι → ℂ[X]} {D h d : ℕ}

/-- Replace a column by the sum of all columns when that choice omits
a form of small order. The determinant itself is unchanged. -/
theorem eulerWron_omit {n : ℕ} {g : Fin n → ℂ[X]} {v : Fin n → ℕ}
    {a u : ℕ} (p : P1) (hw : eulerWron g ≠ 0)
    (hg : ∀ j, (g j).natDegree ≤ D) (hs : (∑ j, g j).natDegree ≤ D)
    (hv : ∀ j, v j ≤ ordAt D (g j) p) (ha : a ≤ ordAt D (∑ j, g j) p)
    (hu : a ≤ u ∨ ∃ j, v j ≤ u) :
    (∑ j, v j) + a ≤ ordAt (n * D) (eulerWron g) p + rowLoss n + u := by
  rcases hu with hu | ⟨j,hj⟩
  · exact Nat.add_le_add ((sum_le_sum fun i _ => hv i).trans (eulerWron_loss p hg hw)) hu
  let g' := Function.update g j (∑ i, g i)
  let v' := Function.update v j a
  have hdet : eulerWron g' = eulerWron g := eulerWron_replace_sum g j
  have hg' (i : Fin n) : (g' i).natDegree ≤ D := by
    by_cases h : i = j
    · simpa only [g', h, Function.update_self] using hs
    · simpa only [g', Function.update_of_ne h] using hg i
  have hv' (i : Fin n) : v' i ≤ ordAt D (g' i) p := by
    by_cases h : i = j
    · simpa only [v', g', h, Function.update_self] using ha
    · simpa only [v', g', Function.update_of_ne h] using hv i
  have h := (sum_le_sum (s := univ) fun i _ => hv' i).trans
    (eulerWron_loss p hg' (hdet ▸ hw))
  rw [hdet, show v' = Function.update v j a from rfl,
    sum_update_of_mem (mem_univ j)] at h
  have hdecomp : (∑ i, v i) = v j + ∑ i ∈ univ \ {j}, v i := by
    simpa only [Function.update_eq_self] using sum_update_of_mem (mem_univ j) v (v j)
  rw [hdecomp]
  omega

/-- A single nonzero form controls vanishing at all points of a circuit.
The degree assigned to this form is the ambient homogeneous bound. -/
theorem exists_eulerWron_bound (hs : s.Nonempty)
    (hf : ∀ i ∈ s, f i ≠ 0 ∧ (f i).natDegree ≤ k i)
    (hY : ∀ i ∈ s, FormDvd (k i) (f i) D (Y i) ∧ Y i ≠ 0)
    (hsum : ∑ i ∈ s, Y i = 0)
    (hlin : ∀ i ∈ s, LinearIndependent ℂ (fun j : s.erase i => Y j)) :
    ∃ W : ℂ[X], W ≠ 0 ∧ W.natDegree ≤ (s.card - 1) * D ∧
      ∀ p, (∑ i ∈ s, ordAt (k i) (f i) p) ≤
        ordAt ((s.card - 1) * D) W p + rowLoss (s.card - 1) +
          ordAt (familyGcdDegree k f s) (s.gcd f) p := by
  obtain ⟨i,hi⟩ := hs
  let n := s.card - 1
  let e : Fin n ≃ ↥(s.erase i) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (card_erase_of_mem hi))).symm
  have hsplit {M : Type} [AddCommMonoid M] (v : ι → M) :
      (∑ j, v (e j)) + v i = ∑ j ∈ s, v j := by
    rw [Equiv.sum_comp e (fun j : s.erase i => v j), sum_coe_sort, sum_erase_add _ _ hi]
  let g := fun j => Y (e j)
  have hw : eulerWron g ≠ 0 := eulerWron_ne_zero g ((hlin i hi).comp e e.injective)
  have he (j : Fin n) : (e j).val ∈ s := mem_of_mem_erase (e j).property
  have hg (j : Fin n) : (g j).natDegree ≤ D := (hY _ (he j)).1.right_bound (hf _ (he j)).2
  refine ⟨eulerWron g, hw, natDegree_eulerWron_le hg, ?_⟩
  intro p
  let v := fun j => ordAt (k j) (f j) p
  have hneg : (∑ j, g j) = -Y i := eq_neg_of_add_eq_zero_left ((hsplit Y).trans hsum)
  have hdiv : FormDvd (k i) (f i) D (∑ j, g j) := by
    rw [hneg]
    simpa only [neg_one_smul] using (hY i hi).1.smul_right (-1)
  have hb := hdiv.right_bound (hf i hi).2
  have hn : (∑ j, g j) ≠ 0 := by rw [hneg]; exact neg_ne_zero.mpr (hY i hi).2
  rw [← hsplit v]
  refine eulerWron_omit p hw hg hb ?_
    ((formDvd_iff_ordAt hdiv.1 (hf i hi).1 (hf i hi).2 hn hb).mp hdiv p) ?_
  · intro j
    exact (formDvd_iff_ordAt (hY _ (he j)).1.1 (hf _ (he j)).1 (hf _ (he j)).2
      (hY _ (he j)).2 (hg j)).mp (hY _ (he j)).1 p
  · obtain ⟨j,hj,hv⟩ := exists_ordAt_le_familyGcd (k := k) ⟨i,hi⟩ (fun i hi => (hf i hi).1) p
    by_cases heq : j = i
    · subst j
      exact Or.inl hv
    · have hm : j ∈ s.erase i := mem_erase.mpr ⟨heq,hj⟩
      exact Or.inr ⟨e.symm ⟨j,hm⟩, by simpa only [e.apply_symm_apply, v] using hv⟩

/-- Sum the local bounds only over the specified roots. Extra roots of the
multipliers do not contribute to the loss. -/
theorem wron_circuit_bound (hs : s.Nonempty)
    (hf : ∀ i ∈ s, f i ≠ 0 ∧ (f i).natDegree ≤ k i)
    (hY : ∀ i ∈ s, FormDvd (k i) (f i) D (Y i) ∧ Y i ≠ 0)
    (hsum : ∑ i ∈ s, Y i = 0)
    (hlin : ∀ i ∈ s, LinearIndependent ℂ (fun j : s.erase i => Y j)) :
    (∑ i ∈ s, k i) ≤ (s.card - 1) * D + familyGcdDegree k f s +
      (s.biUnion fun i => centers (k i) (f i)).card * rowLoss (s.card - 1) := by
  let P := s.biUnion fun i => centers (k i) (f i)
  obtain ⟨W,hW,hWD,hb⟩ := exists_eulerWron_bound hs hf hY hsum hlin
  have heq (i : ι) (hi : i ∈ s) : k i = ∑ p ∈ P, ordAt (k i) (f i) p := by
    calc
      _ = ∑ p ∈ centers (k i) (f i), ordAt (k i) (f i) p := (sum_ordAt (hf i hi).2).symm
      _ = _ := by
        apply sum_subset (fun p hp => mem_biUnion.mpr ⟨i,hi,hp⟩)
        exact fun p _ hp => Nat.eq_zero_of_not_pos (mt (mem_centers (hf i hi).1).mpr hp)
  obtain ⟨i,hi⟩ := hs
  have hg : s.gcd f ≠ 0 := fun h => (hf i hi).1 (gcd_eq_zero_iff.mp h i hi)
  have hgd : (s.gcd f).natDegree ≤ familyGcdDegree k f s := Nat.le_add_right _ _
  have hsum := sum_le_sum (s := P) (fun p _ => hb p)
  rw [sum_comm, ← sum_congr rfl heq, sum_add_distrib, sum_add_distrib,
    sum_const, smul_eq_mul] at hsum
  refine hsum.trans ?_
  rw [add_right_comm]
  exact Nat.add_le_add_right (Nat.add_le_add (sum_ordAt_le hW hWD P)
    (sum_ordAt_le hg hgd P)) _

theorem wron_total_loss (hs : s.card ≤ h)
    (hf : ∀ i ∈ s, (centers (k i) (f i)).card ≤ d) :
    (s.biUnion fun i => centers (k i) (f i)).card * rowLoss (s.card - 1) ≤ h ^ 3 * d := by
  have hP : (s.biUnion fun i => centers (k i) (f i)).card ≤ h * d := by
    refine card_biUnion_le.trans ((sum_le_sum hf).trans ?_)
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right d hs
  have hL := (rowLoss_le_sq (s.card - 1)).trans (Nat.pow_le_pow_left
    ((Nat.sub_le s.card 1).trans hs) 2)
  exact (Nat.mul_le_mul hP hL).trans_eq (by ring)

/-- Bounded multiples are in direct sum if every subfamily has sufficient
degree excess over its homogeneous gcd and the total Wronskian loss. -/
theorem wron_direct (hs : s.card ≤ h)
    (hf : ∀ i ∈ s, f i ≠ 0 ∧ (f i).natDegree ≤ k i ∧ (centers (k i) (f i)).card ≤ d)
    (hgap : ∀ T ⊆ s, 2 ≤ T.card →
      (T.card - 1) * D + familyGcdDegree k f T + h ^ 3 * d < ∑ i ∈ T, k i)
    (hY : ∀ i ∈ s, FormDvd (k i) (f i) D (Y i))
    (hsum : ∑ i ∈ s, Y i = 0) : ∀ i ∈ s, Y i = 0 := by
  by_contra! hne
  obtain ⟨T,Z,hsub,hcard,hZ,hz,hlin⟩ := exists_wron_circuit hY hsum hne
  have hT : T.Nonempty := card_pos.mp (by omega)
  have hbound := wron_circuit_bound (k := k) (f := f) hT
    (fun i hi => ⟨(hf _ (hsub hi)).1, (hf _ (hsub hi)).2.1⟩) hZ hz hlin
  have hloss := wron_total_loss (k := k) (f := f) (d := d)
    ((card_le_card hsub).trans hs) (fun i hi => (hf _ (hsub hi)).2.2)
  exact (not_lt_of_ge (hbound.trans (Nat.add_le_add_left hloss _))) (hgap T hsub hcard)

end SpechtRankExponents
