module

public import SpechtRankExponents.WronLoss
public import SpechtRankExponents.MinimalSelection

/-! Extracting a minimal dependence and measuring it in each projective chart. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents

variable {ι : Type*} {s : Finset ι} {k : ι → ℕ} {f Y : ι → ℂ[X]} {D : ℕ}

theorem FormDvd.smul_right {k : ℕ} {f g : ℂ[X]} (hg : FormDvd k f D g) (a : ℂ) :
    FormDvd k f D (a • g) := by
  obtain ⟨hk, q, hq, rfl⟩ := hg
  exact ⟨hk, a • q, (natDegree_smul_le a q).trans hq, (mul_smul_comm a _ _).symm⟩

theorem FormDvd.right_bound {k : ℕ} {f g : ℂ[X]} (hg : FormDvd k f D g)
    (hf : f.natDegree ≤ k) : g.natDegree ≤ D := by
  obtain ⟨hk, q, hq, rfl⟩ := hg
  exact natDegree_mul_le.trans (by omega)

/-- From a nontrivial sum relation between multiples take a minimal support.
Any deletion then leaves a linearly independent family. -/
theorem exists_wron_circuit (hY : ∀ i ∈ s, FormDvd (k i) (f i) D (Y i))
    (hsum : ∑ i ∈ s, Y i = 0) (hne : ∃ i ∈ s, Y i ≠ 0) :
    ∃ (T : Finset ι) (Z : ι → ℂ[X]), T ⊆ s ∧ 2 ≤ T.card ∧
      (∀ i ∈ T, FormDvd (k i) (f i) D (Z i) ∧ Z i ≠ 0) ∧
      (∑ i ∈ T, Z i) = 0 ∧
      ∀ i ∈ T, LinearIndependent ℂ (fun j : T.erase i => Z j) := by
  let bad := fun T : Finset ι => ∃ Z : ι → ℂ[X],
      (∀ i ∈ T, FormDvd (k i) (f i) D (Z i)) ∧ (∑ i ∈ T, Z i) = 0 ∧ ∃ i ∈ T, Z i ≠ 0
  have hex : (s.powerset.filter bad).Nonempty :=
    ⟨s, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, Y, hY, hsum, hne⟩⟩
  obtain ⟨T,hT,hmin⟩ := exists_minimal hex
  obtain ⟨ht, Z, hZ, hz, j, hj, hj'⟩ := mem_filter.mp hT
  have hsub := mem_powerset.mp ht
  have hdel (i : ι) (hi : i ∈ T) : ¬ bad (T.erase i) := by
    intro h
    have hb : T.erase i ∈ s.powerset.filter bad :=
      mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans (erase_subset i _) hsub), h⟩
    exact (erase_ssubset hi).2 (hmin hb (erase_subset i _))
  have hcard : 2 ≤ T.card := by
    by_contra! h
    obtain ⟨a, ha⟩ := card_eq_one.mp (show T.card = 1 by
      have := card_pos.mpr (show T.Nonempty from ⟨j,hj⟩)
      omega)
    have ht : T = {j} := by simpa only [show j = a by simpa [ha] using hj] using ha
    exact hj' (by simpa [ht] using hz)
  have hnz (i : ι) (hi : i ∈ T) : Z i ≠ 0 := by
    intro h
    apply hdel i hi
    refine ⟨Z, fun a ha => hZ a (mem_of_mem_erase ha), (T.sum_erase h).trans hz,
      j, mem_erase.mpr ⟨?_,hj⟩, hj'⟩
    exact fun hji => hj' (hji.symm ▸ h)
  refine ⟨T, Z, hsub, hcard, fun i hi => ⟨hZ i hi, hnz i hi⟩, hz, ?_⟩
  intro i hi
  by_contra h
  obtain ⟨a,ha,j',hj'⟩ := Fintype.not_linearIndependent_iff.mp h
  let c := fun j => if hj : j ∈ T.erase i then a ⟨j,hj⟩ else 0
  have hc (j : T.erase i) : c j = a j := by simp only [c, dite_eq_left j.property]
  apply hdel i hi
  refine ⟨fun j => c j • Z j, fun j hj => (hZ j (mem_of_mem_erase hj)).smul_right _, ?_,
    j'.val, j'.property, ?_⟩
  · rw [← sum_coe_sort]
    simpa only [hc] using ha
  · change c j' • Z j' ≠ 0
    rw [hc]
    exact smul_ne_zero hj' (hnz _ (mem_of_mem_erase j'.property))

/-- At any point the order recorded for the homogeneous gcd dominates
the smallest order among the forms, even if infinity occurs. -/
theorem exists_ordAt_le_familyGcd (hs : s.Nonempty)
    (hf : ∀ i ∈ s, f i ≠ 0) (p : P1) :
    ∃ i ∈ s, ordAt (k i) (f i) p ≤ ordAt (familyGcdDegree k f s) (s.gcd f) p := by
  obtain ⟨i, hi, he⟩ := exists_mem_eq_inf' hs (fun i => ordAt (k i) (f i) p)
  refine ⟨i, hi, ?_⟩
  rw [← he]
  cases p with
  | none =>
    simp only [ordAt, familyGcdDegree, dite_eq_left hs, Nat.add_sub_cancel_left, le_refl]
  | some z =>
    have hg : s.gcd f ≠ 0 := fun h => hf i hi (gcd_eq_zero_iff.mp h i hi)
    simp only [ordAt]
    rw [le_rootMultiplicity_iff hg]
    apply Finset.dvd_gcd
    intro j hj
    rw [← le_rootMultiplicity_iff (hf j hj)]
    exact inf'_le (fun i => (f i).rootMultiplicity z) hj

end SpechtRankExponents
