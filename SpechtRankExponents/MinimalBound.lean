module

public import SpechtRankExponents.MinimalContradiction
public import SpechtRankExponents.MinimalRank
public import SpechtRankExponents.WronDirect

/-! A uniform bound for divisibility-minimal annihilators with few roots. -/
@[expose] public section
noncomputable section
open Polynomial Finset Module
open scoped Classical

namespace SpechtRankExponents

/-- The allocation inequalities imply a dimension bound. Indices with
zero allocation are discarded only for the direct sum. -/
theorem allocated_rank {ι : Type*} {J : Finset ι} {k a : ι → ℕ} {A : ι → ℂ[X]}
    {j h d K : ℕ} (hK : K = h ^ 3 * (d + 1) + 1) (hJ : J.card ≤ h)
    (hA : ∀ i ∈ J, A i ≠ 0 ∧ (A i).natDegree ≤ k i ∧
      (centers (k i) (A i)).card ≤ d ∧ k i + a i + K ≤ j)
    (hall : ∀ T ⊆ J, T.Nonempty → (∑ i ∈ T, a i) + familyGcdDegree k A T + K ≤ j) :
    ∑ i ∈ J, a i ≤ finrank ℂ (generated J k A j) := by
  subst K
  let S := J.filter fun i => 0 < a i
  have hs : S ⊆ J := filter_subset _ _
  have hcard := (card_le_card hs).trans hJ
  have hf := fun i hi => hA i (hs hi)
  obtain ⟨b, F, hF, hb, hgap⟩ :=
    exists_padded_family (a := a) (D := j) (h := h) (d := d) (f := A) (k := k) (s := S)
      (fun i hi => ⟨(hf i hi).1, (hf i hi).2.1, (hf i hi).2.2.1⟩)
      (fun i hi => ⟨(mem_filter.mp hi).2, (hf i hi).2.2.2⟩)
      (fun T hT => hall T (hT.trans hs))
  have hk (i : ι) (hi : i ∈ J) : (A i).natDegree ≤ k i ∧ k i ≤ j := by
    obtain ⟨_, h₁, _, h₂⟩ := hA i hi
    exact ⟨h₁, by omega⟩
  have hsum : (∑ i ∈ S, a i) = ∑ i ∈ J, a i :=
    sum_filter_of_ne (fun _ _ hn => Nat.pos_of_ne_zero hn)
  rw [← hsum]
  exact generated_rank_of_direct hs hk hF
    (fun _ hY hy => wron_direct hcard hb hgap hY hy)

/-- A family with too many available dimensions produces a common
annihilating factor of at least two of its members. -/
theorem no_minimal_overload {s : Finset (ℕ × ℂ[X])} {D d K : ℕ} {c : ℕ → ℂ}
    (hK : K = s.card ^ 3 * (d + 1) + 1)
    (hf : ∀ x ∈ s, x.2.Monic ∧ MinimalAnnihilator D c x.1 x.2 ∧
      (centers x.1 x.2).card ≤ d)
    (hsmall : ∀ x ∈ s, x.1 + 3 * K < D)
    (hlarge : D < ∑ x ∈ s, (D - x.1 - 3 * K)) : False := by
  obtain ⟨J, A, a, hJ, hcard, hm, hG, hGm, hA, hsum, hzero, hall⟩ :=
    exists_gcd_allocation (f := Prod.snd) (k := Prod.fst)
      (fun x hx => (hf x hx).2.1.1)
      (fun x hx => (hf x hx).2.1.2.1.2.1) hsmall hlarge
  let m := familyGcdDegree Prod.fst Prod.snd J
  let k := fun x : ℕ × ℂ[X] => x.1 - m
  let j := D - m - 2 * K
  have hpos : 0 < K := hK ▸ Nat.succ_pos _
  change m + 3 * K < D at hm
  have hAi (x : ℕ × ℂ[X]) (hx : x ∈ J) : A x ≠ 0 ∧ (A x).natDegree ≤ k x ∧
      (centers (k x) (A x)).card ≤ d ∧ k x + a x + K ≤ j := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hA x hx
    change m ≤ x.1 at h₁
    obtain ⟨_, hmin, hd⟩ := hf x (hJ hx)
    have hdvd : FormDvd (k x) (A x) x.1 x.2 := by
      unfold k
      exact ⟨by omega, J.gcd Prod.snd, by rw [Nat.sub_sub_self h₁]; exact hGm,
        h₂.trans (mul_comm _ _)⟩
    have hcent := (card_le_card (hdvd.centers_subset h₃ hmin.1 hmin.2.1.2.1)).trans hd
    refine ⟨hdvd.ne_zero hmin.1, h₃, hcent, ?_⟩
    have := hsmall x (hJ hx)
    unfold k j
    omega
  have ht (T) (hT : T ⊆ J) (ht : T.Nonempty) :
      (∑ i ∈ T, a i) + familyGcdDegree k A T + K ≤ j := by
    have ha : (∑ i ∈ T, a i) + familyGcdDegree k A T ≤ D - m - 3 * K := hall T hT ht
    unfold j
    omega
  have hr := allocated_rank hK (card_le_card hJ) hAi ht
  have hfull : degreeLE ℂ ↑(D - m : ℕ) ≤ generated J k A (D - m) := by
    apply degreeLE_le_generated J k A j (D-m) (card_pos.mp (by omega)) _ hzero
      (Nat.sub_le _ _)
    · change (∑ i ∈ J, a i) = D - m - 3 * K at hsum
      have hj : j = D - m - 2 * K := rfl
      omega
    intro x hx
    obtain ⟨hn, hk, _, ha⟩ := hAi x hx
    exact ⟨hn, hk, by omega⟩
  have hga : Annihilates D c m (J.gcd Prod.snd) :=
    annihilates_common_of_generated (k := Prod.fst) (f := Prod.snd) (by omega) hGm
      (fun x hx => (hf x (hJ hx)).2.1.2.1)
      (fun x hx => ⟨(hA x hx).1, (hA x hx).2.1⟩) hfull
  have hmon := monic_normalize hG
  rw [Finset.normalize_gcd] at hmon
  have hle := minimal_family_card_of_common hmon hga J (by
    intro x hx
    obtain ⟨hmon', hmin, _⟩ := hf x (hJ hx)
    exact ⟨hmon', hmin, familyGcd_dvd hx hmin.1 hmin.2.1.2.1⟩)
  omega

/-- Uniform cardinality bound for monic minimal representatives, with
arbitrary centre sets of cardinality at most the specified bound. -/
theorem minimal_card {ρ : ℝ} (hρ : 0 < ρ) (d : ℕ) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ (c : ℕ → ℂ) (s : Finset (ℕ × ℂ[X])),
      (∀ x ∈ s, x.2.Monic ∧ MinimalAnnihilator D c x.1 x.2 ∧
        (centers x.1 x.2).card ≤ d ∧ (x.1 : ℝ) ≤ (1 - ρ) * D) →
      s.card ≤ ⌊1 / ρ⌋₊ := by
  let K := (⌊1 / ρ⌋₊ + 1) ^ 3 * (d + 1) + 1
  obtain ⟨D₀, hD₀⟩ :=
    minimal_allocation_threshold (ι := ℕ × ℂ[X]) hρ (3 * K)
  refine ⟨D₀, ?_⟩
  intro D hD c s hs
  by_contra! h
  obtain ⟨t, ht, hcard⟩ := exists_subset_card_eq h
  obtain ⟨hsmall, hlarge⟩ := hD₀ D hD t Prod.fst hcard (fun i hi => (hs i (ht hi)).2.2.2)
  apply no_minimal_overload (d := d) (c := c) _ _ hsmall hlarge
  · rw [hcard]
  intro i hi
  obtain ⟨hm, ha, hd, _⟩ := hs i (ht hi)
  exact ⟨hm, ha, hd⟩

/-- The entire list exists simultaneously, even for a smaller degree
cutoff. Each admissible annihilator has a divisor on this same list. -/
theorem minimal_list {ρ : ℝ} (hρ : 0 < ρ) (d : ℕ) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ (c : ℕ → ℂ) (r : ℕ), (r : ℝ) ≤ (1 - ρ) * D →
      ∃ s : Finset (ℕ × ℂ[X]), s.card ≤ ⌊1 / ρ⌋₊ ∧
        (∀ x, x ∈ s ↔ x.2.Monic ∧ MinimalAnnihilator D c x.1 x.2 ∧
          x.1 ≤ r ∧ (centers x.1 x.2).card ≤ d) ∧
        ∀ (k : ℕ) (f : ℂ[X]), k ≤ r → f ≠ 0 → Annihilates D c k f →
          (centers k f).card ≤ d → ∃ x ∈ s, FormDvd x.1 x.2 k f := by
  obtain ⟨D₀, hD₀⟩ := minimal_card hρ d
  refine ⟨D₀, ?_⟩
  intro D hD c r hr
  let S : Set (ℕ × ℂ[X]) := {x | x.2.Monic ∧ MinimalAnnihilator D c x.1 x.2 ∧
    x.1 ≤ r ∧ (centers x.1 x.2).card ≤ d}
  have hb (s : Finset (ℕ × ℂ[X])) (hs : ↑s ⊆ S) : s.card ≤ ⌊1 / ρ⌋₊ := by
    apply hD₀ D hD c s
    intro x hx
    obtain ⟨hm, ha, hk, hd⟩ := hs hx
    exact ⟨hm, ha, hd, (Nat.cast_le.mpr hk).trans hr⟩
  have hS : S.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊1 / ρ⌋₊ + 1)
    exact Nat.not_succ_le_self _ (hc ▸ hb t ht)
  refine ⟨hS.toFinset, hb _ (by simp), fun x => hS.mem_toFinset, ?_⟩
  intro k f hk hf ha hd
  obtain ⟨m, g, hmon, hmin, hg⟩ := ha.exists_minimal_dvd hf
  exact ⟨(m, g), hS.mem_toFinset.mpr
    ⟨hmon, hmin, hg.1.trans hk,
      (card_le_card (hg.centers_subset hmin.2.1.2.1 hf ha.2.1)).trans hd⟩, hg⟩

end SpechtRankExponents
