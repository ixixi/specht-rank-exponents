module

public import SpechtRankExponents.Minimal

/-! Selection of an overloaded subfamily and allocation of dimensions
after removing its homogeneous gcd. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents
variable {ι : Type*} {D L : ℕ} {k : ι → ℕ} {f : ι → ℂ[X]} {s : Finset ι}

/-- Homogeneous degree of the gcd of a nonempty family. -/
def familyGcdDegree (k : ι → ℕ) (f : ι → ℂ[X]) (s : Finset ι) : ℕ :=
  (s.gcd f).natDegree + if hs : s.Nonempty then s.inf' hs (fun i => k i - (f i).natDegree) else 0

theorem familyGcdDegree_singleton (k : ι → ℕ) (f : ι → ℂ[X]) {i : ι}
    (hi : (f i).natDegree ≤ k i) : familyGcdDegree k f {i} = k i := by
  simp only [familyGcdDegree, gcd_singleton, natDegree_normalize, singleton_nonempty,
    ↓reduceDIte, inf'_singleton, Nat.add_sub_of_le hi]

theorem familyGcd_dvd {i : ι} (hi : i ∈ s) (hf : f i ≠ 0) (hk : (f i).natDegree ≤ k i) :
    FormDvd (familyGcdDegree k f s) (s.gcd f) (k i) (f i) := by
  have hs : s.Nonempty := ⟨i, hi⟩
  have hg : s.gcd f ≠ 0 := fun h => hf (gcd_eq_zero_iff.mp h i hi)
  obtain ⟨q, hq⟩ := Finset.gcd_dvd (f := f) hi
  have hn : q ≠ 0 := by rintro rfl; exact hf (hq.trans (mul_zero _))
  have hd : (f i).natDegree = (s.gcd f).natDegree + q.natDegree := by
    conv_lhs => rw [hq, natDegree_mul hg hn]
  have hu := inf'_le (fun j => k j - (f j).natDegree) hi
  simp only [familyGcdDegree, dite_eq_left hs]
  exact ⟨by omega, q, by omega, hq⟩

/-- Removing a common form subtracts exactly its formal degree from the
degree of every nonempty subfamily gcd. -/
theorem familyGcdDegree_factor (hs : s.Nonempty) {m : ℕ} {G : ℂ[X]} {A : ι → ℂ[X]}
    (hG : G ≠ 0) (hGm : G.natDegree ≤ m)
    (hf : ∀ i ∈ s, f i ≠ 0) (hk : ∀ i ∈ s, m ≤ k i)
    (hA : ∀ i ∈ s, f i = G * A i ∧ (A i).natDegree ≤ k i - m) :
    familyGcdDegree k f s = m + familyGcdDegree (fun i => k i - m) A s := by
  have hc : s.gcd f = normalize G * s.gcd A := by
    rw [← Finset.gcd_mul_left]
    exact Finset.gcd_congr rfl (fun i hi => (hA i hi).1)
  have hg : s.gcd A ≠ 0 := by
    obtain ⟨i, hi⟩ := hs
    intro h
    exact hf i hi (by rw [(hA i hi).1, gcd_eq_zero_iff.mp h i hi, mul_zero])
  let r := fun i => k i - (f i).natDegree
  let t := fun i => (k i - m) - (A i).natDegree
  have he (i : ι) (hi : i ∈ s) : r i = (m - G.natDegree) + t i := by
    have hn : A i ≠ 0 := by
      intro h
      exact hf i hi (by rw [(hA i hi).1, h, mul_zero])
    unfold r t
    rw [(hA i hi).1, natDegree_mul hG hn]
    have := (hA i hi).2
    have := hk i hi
    omega
  obtain ⟨i, hi, hr⟩ := exists_mem_eq_inf' hs r
  obtain ⟨j, hj, ht⟩ := exists_mem_eq_inf' hs t
  have hle := inf'_le r hj
  have hle' := inf'_le t hi
  rw [hr, he i hi, he j hj] at hle
  rw [ht] at hle'
  have hinf : s.inf' hs r = (m - G.natDegree) + s.inf' hs t := by
    rw [hr, ht, he i hi]
    omega
  simp only [familyGcdDegree, dite_eq_left hs, hc, natDegree_mul (monic_normalize hG).ne_zero hg,
    natDegree_normalize]
  change (G.natDegree + (s.gcd A).natDegree) + s.inf' hs r =
    m + ((s.gcd A).natDegree + s.inf' hs t)
  omega

private theorem allocate_le_sum (s : Finset ι) (w : ι → ℕ) (b : ℕ)
    (hb : b ≤ ∑ i ∈ s, w i) :
    ∃ a : ι → ℕ, (∀ i ∈ s, a i ≤ w i) ∧ ∑ i ∈ s, a i = b := by
  induction s using Finset.induction_on generalizing b with
  | empty => exact ⟨fun _ => 0, by simp, by simp at hb; simp [hb]⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at hb
    obtain ⟨a, ha, he⟩ := ih (b - w i) (by omega)
    refine ⟨fun j => if j = i then min b (w i) else a j, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp
      · simpa only [ite_eq_right (ne_of_mem_of_not_mem hj hi)] using ha j hj
    · rw [sum_insert hi, ite_eq_left rfl]
      have h : (∑ j ∈ s, if j = i then min b (w i) else a j) = ∑ j ∈ s, a j :=
        sum_congr rfl (fun j hj => ite_eq_right (ne_of_mem_of_not_mem hj hi))
      rw [h, he]
      omega

/-- If the available dimensions exceed D, choose an inclusion-minimal
subfamily whose available dimensions exceed its reduced ambient degree.
Each nonempty subfamily then satisfies the gcd inequality for the allocated
dimensions. The parameter L is three times the Wronskian loss allowance. -/
theorem exists_gcd_allocation (hf : ∀ i ∈ s, f i ≠ 0)
    (hk : ∀ i ∈ s, (f i).natDegree ≤ k i)
    (hsmall : ∀ i ∈ s, k i + L < D)
    (hlarge : D < ∑ i ∈ s, (D - k i - L)) :
    ∃ (J : Finset ι) (A : ι → ℂ[X]) (a : ι → ℕ), J ⊆ s ∧ 2 ≤ J.card ∧
      let m := familyGcdDegree k f J
      m + L < D ∧ J.gcd f ≠ 0 ∧ (J.gcd f).natDegree ≤ m ∧
      (∀ i ∈ J, m ≤ k i ∧ f i = J.gcd f * A i ∧
        (A i).natDegree ≤ k i - m ∧ a i ≤ D - k i - L) ∧
      (∑ i ∈ J, a i) = D - m - L ∧
      familyGcdDegree (fun i => k i - m) A J = 0 ∧
      ∀ S ⊆ J, S.Nonempty →
        (∑ i ∈ S, a i) + familyGcdDegree (fun i => k i - m) A S ≤ D - m - L := by
  let w := fun i => D - k i - L
  let bad := fun T : Finset ι =>
    T.Nonempty ∧ D < (∑ i ∈ T, w i) + familyGcdDegree k f T + L
  have hs : s.Nonempty := by
    by_contra hn
    simp [not_nonempty_iff_eq_empty.mp hn] at hlarge
  have hex : (s.powerset.filter bad).Nonempty := by
    refine ⟨s, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hs, ?_⟩⟩
    exact hlarge.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  obtain ⟨J, hJ, hmin⟩ := exists_minimal hex
  obtain ⟨hJs, hne, hJ⟩ := mem_filter.mp hJ
  have hsub := mem_powerset.mp hJs
  have hcard : 2 ≤ J.card := by
    by_contra! h
    obtain ⟨i, rfl⟩ := card_eq_one.mp (show J.card = 1 by
      have := card_pos.mpr hne
      omega)
    have hi := hsub (mem_singleton_self i)
    rw [familyGcdDegree_singleton k f (hk i hi), sum_singleton] at hJ
    unfold w at hJ
    have := hsmall i hi
    omega
  let m := familyGcdDegree k f J
  have hexA : ∀ i ∈ J, m ≤ k i ∧ ∃ q, (q : ℂ[X]).natDegree ≤ k i - m ∧
      f i = J.gcd f * q :=
    fun i hi => familyGcd_dvd hi (hf i (hsub hi)) (hk i (hsub hi))
  have hmk : ∀ i ∈ J, m ≤ k i := fun i hi => (hexA i hi).1
  choose! A hA using fun i hi => (hexA i hi).2
  obtain ⟨j, hj⟩ := hne
  have hm : m + L < D := by
    have := hsmall j (hsub hj)
    have := hmk j hj
    omega
  have hg : J.gcd f ≠ 0 := fun h => hf j (hsub hj) (gcd_eq_zero_iff.mp h j hj)
  have hgm : (J.gcd f).natDegree ≤ m := Nat.le_add_right _ _
  have hfactor (S : Finset ι) (hSJ : S ⊆ J) (hneS : S.Nonempty) :
      familyGcdDegree k f S = m + familyGcdDegree (fun i => k i - m) A S :=
    familyGcdDegree_factor hneS hg hgm (fun i hi => hf i (hsub (hSJ hi)))
      (fun i hi => hmk i (hSJ hi)) (fun i hi => (hA i (hSJ hi)).symm)
  have hzero : familyGcdDegree (fun i => k i - m) A J = 0 := by
    have h : m = m + familyGcdDegree (fun i => k i - m) A J := hfactor J Subset.rfl ⟨j,hj⟩
    omega
  change D < (∑ i ∈ J, w i) + m + L at hJ
  obtain ⟨a, ha, hsum⟩ := allocate_le_sum J w (D - m - L) (by omega)
  refine ⟨J, A, a, hsub, hcard, hm, hg, hgm, ?_, hsum, hzero, ?_⟩
  · exact fun i hi => ⟨hmk i hi, (hA i hi).2, (hA i hi).1, ha i hi⟩
  intro S hSJ hs'
  by_cases hJS : J ⊆ S
  · have he := Subset.antisymm hJS hSJ
    rw [← he, hzero, hsum, add_zero]
  have hle : (∑ i ∈ S, w i) + familyGcdDegree k f S + L ≤ D := by
    by_contra! h
    exact hJS (hmin (mem_filter.mpr ⟨mem_powerset.mpr (hSJ.trans hsub), hs', h⟩) hSJ)
  rw [hfactor S hSJ hs'] at hle
  have hw : ∑ i ∈ S, a i ≤ ∑ i ∈ S, w i :=
    sum_le_sum (fun i hi => ha i (hSJ hi))
  change _ + familyGcdDegree (fun i => k i - m) A S ≤ D - m - L
  omega

/-- Uniform size threshold for the two numerical hypotheses of the
allocation lemma. It depends only on the density, the number of forms
and the fixed loss, never on the functional. -/
theorem gcd_allocation_threshold {h : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hh : 1 < (h : ℝ)*ρ)
    (L : ℕ) : ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ (s : Finset ι) (k : ι → ℕ),
      s.card = h → (∀ i ∈ s, (k i : ℝ) ≤ (1-ρ) * D) →
      (∀ i ∈ s, k i + L < D) ∧ D < ∑ i ∈ s, (D - k i - L) := by
  obtain ⟨D₀, hD₀⟩ := exists_nat_gt (max ((L : ℝ) / ρ) ((h : ℝ)*L / ((h : ℝ)*ρ-1)))
  refine ⟨D₀, ?_⟩
  intro D hD s k hs hk
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp (hD₀.trans_le (Nat.cast_le.mpr hD))
  have hL := (div_lt_iff₀ hρ).mp h₁
  have hh' := (div_lt_iff₀ (by linarith : 0 < (h : ℝ)*ρ-1)).mp h₂
  have hsmall (i : ι) (hi : i ∈ s) : k i + L < D := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_add]
    linarith [hk i hi]
  refine ⟨hsmall, (Nat.cast_lt (α := ℝ)).mp ?_⟩
  rw [Nat.cast_sum]
  calc
    _ < ∑ _i ∈ s, (ρ*D - L) := by
      rw [sum_const, nsmul_eq_mul, hs]
      linarith
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have := hsmall i hi
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      linarith [hk i hi]

/-- At the first forbidden cardinality, the threshold is valid for any
fixed bound on the loss. -/
theorem minimal_allocation_threshold {ρ : ℝ} (hρ : 0 < ρ) (L : ℕ) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ (s : Finset ι) (k : ι → ℕ),
      s.card = ⌊1 / ρ⌋₊ + 1 → (∀ i ∈ s, (k i : ℝ) ≤ (1-ρ) * D) →
      (∀ i ∈ s, k i + L < D) ∧ D < ∑ i ∈ s, (D - k i - L) := by
  apply gcd_allocation_threshold hρ
  rw [Nat.cast_add, Nat.cast_one, ← div_lt_iff₀ hρ]
  exact Nat.lt_floor_add_one _

end SpechtRankExponents
