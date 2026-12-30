module

public import SpechtRankExponents.MinimalSelection

/-! Auxiliary roots for the multiple spaces in the Wronskian argument. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents
variable {ι : Type*} {s : Finset ι} {k e : ι → ℕ} {f : ι → ℂ[X]} {z : ι → ℂ}

private theorem choose_outside (s : Finset ι) (u : Finset ℂ) :
    ∃ z : ι → ℂ, Set.InjOn z ↑s ∧ ∀ i ∈ s, z i ∉ u := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨z, hinj, hu⟩ := ih
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (u ∪ s.image z)
    rw [mem_union, not_or] at hx
    have hne (j : ι) (hj : j ∈ s) : z j ≠ x :=
      fun he => hx.2 (mem_image.mpr ⟨j, hj, he⟩)
    refine ⟨fun j => if j = i then x else z j, ?_, ?_⟩
    · intro j hj l hl
      change j ∈ insert i s at hj
      change l ∈ insert i s at hl
      rcases mem_insert.mp hj with rfl | hjs <;> rcases mem_insert.mp hl with rfl | hls
      · simp
      · simp [ne_of_mem_of_not_mem hls hi, (hne l hls).symm]
      · simp [ne_of_mem_of_not_mem hjs hi, hne j hjs]
      · simp only [ite_eq_right (ne_of_mem_of_not_mem hjs hi),
          ite_eq_right (ne_of_mem_of_not_mem hls hi)]
        exact fun he => hinj hjs hls he
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · simpa using hx.1
    · simpa only [ite_eq_right (ne_of_mem_of_not_mem hj hi)] using hu j hj

/-- Select distinct finite points simultaneously outside all the root sets. -/
theorem exists_fresh_roots (s : Finset ι) (f : ι → ℂ[X]) (hf : ∀ i ∈ s, f i ≠ 0) :
    ∃ z : ι → ℂ, Set.InjOn z ↑s ∧ ∀ i ∈ s, ∀ j ∈ s, ¬ (f i).IsRoot (z j) := by
  obtain ⟨z, hinj, hz⟩ := choose_outside s (s.biUnion fun i => (f i).roots.toFinset)
  refine ⟨z, hinj, ?_⟩
  intro i hi j hj h
  exact hz j hj (mem_biUnion.mpr ⟨i, hi,
    Multiset.mem_toFinset.mpr ((mem_roots (hf i hi)).mpr h)⟩)

theorem fresh_degree {F : ℂ[X]} (hF : F ≠ 0) (u : ℂ) (n : ℕ) :
    (F * (X - C u) ^ n).natDegree = F.natDegree + n := by
  rw [natDegree_mul hF (pow_ne_zero _ (X_sub_C_ne_zero _)), natDegree_pow,
    natDegree_X_sub_C, mul_one]

theorem fresh_rootMultiplicity {F : ℂ[X]} (hF : F ≠ 0) {u x : ℂ} (hx : x ≠ u)
    (n : ℕ) : (F * (X - C u) ^ n).rootMultiplicity x = F.rootMultiplicity x := by
  rw [rootMultiplicity_mul (mul_ne_zero hF (pow_ne_zero _ (X_sub_C_ne_zero _))),
    rootMultiplicity_eq_zero (show ¬IsRoot ((X - C u) ^ n) x by
      simp [IsRoot, pow_ne_zero _ (sub_ne_zero.mpr hx)]), add_zero]

theorem fresh_centers_card {F : ℂ[X]} (hF : F ≠ 0) (u : ℂ) (n m : ℕ) :
    (centers (m + n) (F * (X - C u) ^ n)).card ≤ (centers m F).card + 1 := by
  refine le_trans (card_le_card ?_) (card_insert_le (some u) (centers m F))
  intro p hp
  rw [mem_centers (mul_ne_zero hF (pow_ne_zero _ (X_sub_C_ne_zero _)))] at hp
  rw [mem_insert, mem_centers hF]
  cases p with
  | none =>
    right
    rw [ordAt, fresh_degree hF] at hp
    rw [ordAt]
    omega
  | some x =>
    by_cases hx : x = u
    · exact Or.inl (congrArg _ hx)
    rw [ordAt, fresh_rootMultiplicity hF hx] at hp
    exact Or.inr hp


/-- Distinct additional linear factors do not affect any gcd involving at
least two forms. The ordinary root multiplicities and the common vanishing
at infinity are checked separately. -/
theorem fresh_familyGcdDegree (k e : ι → ℕ) (hs : 2 ≤ s.card) (hf : ∀ i ∈ s, f i ≠ 0)
    (hinj : Set.InjOn z ↑s) (hz : ∀ i ∈ s, ∀ j ∈ s, ¬ (f i).IsRoot (z j)) :
    familyGcdDegree (fun i => k i + e i) (fun i => f i * (X - C (z i)) ^ e i) s =
      familyGcdDegree k f s := by
  let F := fun i => f i * (X - C (z i)) ^ e i
  have hF (i : ι) (hi : i ∈ s) : F i ≠ 0 :=
    mul_ne_zero (hf i hi) (pow_ne_zero _ (X_sub_C_ne_zero _))
  have hne := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨r, hr⟩ := hne
  have hG : s.gcd F ≠ 0 := fun h => hF r hr (gcd_eq_zero_iff.mp h r hr)
  have hg : s.gcd f ≠ 0 := fun h => hf r hr (gcd_eq_zero_iff.mp h r hr)
  have hu (i : ι) (hi : i ∈ s) (x : ℂ) (hx : x ≠ z i) :
      (s.gcd F).rootMultiplicity x ≤ (f i).rootMultiplicity x := by
    rw [← fresh_rootMultiplicity (hf i hi) hx (e i)]
    exact (le_rootMultiplicity_iff (hF i hi)).mpr
      (dvd_trans ((le_rootMultiplicity_iff hG).mp le_rfl) (Finset.gcd_dvd hi))
  have hdiv : s.gcd F ∣ s.gcd f := by
    apply Finset.dvd_gcd
    intro i hi
    rw [IsAlgClosed.dvd_iff_roots_le_roots hG (hf i hi), Multiset.le_iff_count]
    simp only [count_roots]
    intro x
    by_cases hx : x = z i
    · subst x
      obtain ⟨j, hj, hji⟩ := s.exists_mem_ne hs i
      have h := hu j hj (z i) (fun he => hji (hinj hj hi he.symm))
      rw [rootMultiplicity_eq_zero (hz j hj i hi)] at h
      exact h.trans (Nat.zero_le _)
    · exact hu i hi x hx
  have hdiv' : s.gcd f ∣ s.gcd F := Finset.dvd_gcd fun i hi =>
    dvd_trans (Finset.gcd_dvd hi) (dvd_mul_right _ _)
  have he := le_antisymm (natDegree_le_of_dvd hdiv hg) (natDegree_le_of_dvd hdiv' hG)
  change familyGcdDegree (fun i => k i + e i) F s = _
  simp only [familyGcdDegree, dite_eq_left (show s.Nonempty from ⟨r, hr⟩), he]
  congr 1
  apply Finset.inf'_congr ⟨r, hr⟩ rfl
  intro i hi
  simp [F, fresh_degree (hf i hi)]
  omega

/-- The positive allocations prescribe multiples with just enough room for
their coefficients. The slack in each subfamily survives the addition of
the new factors and pays for all derivative losses. -/
theorem exists_padded_family {D h d : ℕ} {a : ι → ℕ}
    (hf : ∀ i ∈ s, f i ≠ 0 ∧ (f i).natDegree ≤ k i ∧
      (centers (k i) (f i)).card ≤ d)
    (ha : ∀ i ∈ s, 0 < a i ∧ k i + a i + (h ^ 3 * (d + 1) + 1) ≤ D)
    (hall : ∀ T ⊆ s, T.Nonempty →
      (∑ i ∈ T, a i) + familyGcdDegree k f T + (h ^ 3 * (d + 1) + 1) ≤ D) :
    ∃ (b : ι → ℕ) (F : ι → ℂ[X]),
      (∀ i ∈ s, F i ≠ 0 ∧ FormDvd (k i) (f i) (b i) (F i) ∧
        b i ≤ D ∧ D + 1 = b i + a i) ∧
      (∀ i ∈ s, F i ≠ 0 ∧ (F i).natDegree ≤ b i ∧ (centers (b i) (F i)).card ≤ d + 1) ∧
      ∀ T ⊆ s, 2 ≤ T.card →
        (T.card - 1) * D + familyGcdDegree b F T + h ^ 3 * (d + 1) < ∑ i ∈ T, b i := by
  obtain ⟨z, hinj, hz⟩ := exists_fresh_roots s f (fun i hi => (hf i hi).1)
  let e := fun i => D + 1 - (k i + a i)
  let b := fun i => k i + e i
  let F := fun i => f i * (X - C (z i)) ^ e i
  have he (i : ι) (hi : i ∈ s) : h ^ 3 * (d + 1) + 1 + 1 ≤ e i ∧
      b i ≤ D ∧ b i + a i = D + 1 := by
    have := ha i hi
    unfold b e
    omega
  have hF (i : ι) (hi : i ∈ s) : F i ≠ 0 :=
    mul_ne_zero (hf i hi).1 (pow_ne_zero _ (X_sub_C_ne_zero _))
  refine ⟨b, F, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨hF i hi, ⟨Nat.le_add_right _ _, (X - C (z i)) ^ e i, ?_, rfl⟩,
      (he i hi).2.1, (he i hi).2.2.symm⟩
    simp [b, natDegree_pow]
  · intro i hi
    obtain ⟨hn, hk, hd⟩ := hf i hi
    exact ⟨hF i hi, (fresh_degree hn (z i) (e i)).le.trans (Nat.add_le_add_right hk _),
      (fresh_centers_card hn _ _ _).trans (Nat.add_le_add_right hd _)⟩
  intro T hT hc
  have hg : familyGcdDegree b F T = familyGcdDegree k f T :=
    fresh_familyGcdDegree k e hc (fun i hi => (hf i (hT hi)).1)
      (hinj.mono (show (↑T : Set ι) ⊆ ↑s from hT))
      (fun i hi j hj => hz i (hT hi) j (hT hj))
  have hsum : (∑ i ∈ T, b i) + (∑ i ∈ T, a i) = T.card * (D + 1) := by
    rw [← sum_add_distrib]
    exact (sum_congr rfl (fun i hi => (he i (hT hi)).2.2)).trans (by
      rw [sum_const, nsmul_eq_mul, Nat.cast_id])
  have hD := hall T hT (card_pos.mp (by omega))
  rw [hg, Nat.sub_mul, one_mul]
  rw [Nat.mul_add, mul_one] at hsum
  have := Nat.mul_le_mul_right D (show 1 ≤ T.card by omega)
  rw [one_mul] at this
  omega

end SpechtRankExponents
