module

public import SpechtRankExponents.MinimalPolar

/-! Counting single-root minimal annihilators and realizing the sharp bound. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents
variable {D : ℕ} {c : ℕ → ℂ} {ρ : ℝ}

/-- Distinct monic single-root minimal annihilators consume disjoint
multiplicities of the polar. -/
theorem minimal_pure_weight (hc : ∃ j ≤ D, c j ≠ 0)
    (s : Finset (ℕ × ℂ[X]))
    (hs : ∀ x ∈ s, x.2.Monic ∧ MinimalAnnihilator D c x.1 x.2 ∧
      (centers x.1 x.2).card ≤ 1) :
    ∑ x ∈ s, (D-x.1+1) ≤ D := by
  have he : ∀ x ∈ s, ∃ p : P1,
      x.2 = lineAt p ^ x.1 ∧ ordAt D (polar D c) (polarPoint p) = D-x.1+1 :=
    fun x hx => (hs x hx).2.1.pure (hs x hx).1 hc (hs x hx).2.2
  choose! p hp using he
  have hinj : Set.InjOn (fun x => polarPoint (p x)) ↑s := by
    intro x hx y hy h
    have hxy := polarPoint_injective h
    have hx' := hp x hx
    have hy' := hp y hy
    have hdx := (hs x hx).2.1.2.1.1
    have hdy := (hs y hy).2.1.2.1.1
    rw [hxy] at hx'
    have he : x.1 = y.1 := by omega
    exact Prod.ext he (by rw [hx'.1, hy'.1, he])
  have h := sum_ordAt_le (polar_ne_zero hc) (polar_degree D c)
    (s.image (fun x => polarPoint (p x)))
  rw [sum_image hinj] at h
  exact (sum_congr rfl (fun x hx => (hp x hx).2.symm)).le.trans h

/-- The single-root case holds for every D. -/
theorem minimal_pure_card (hc : ∃ j ≤ D, c j ≠ 0) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (s : Finset (ℕ × ℂ[X]))
    (hs : ∀ x ∈ s, x.2.Monic ∧ MinimalAnnihilator D c x.1 x.2 ∧
      (centers x.1 x.2).card ≤ 1 ∧ (x.1 : ℝ) ≤ (1-ρ) * D) :
    s.card ≤ ⌊1 / ρ⌋₊ := by
  have hw := minimal_pure_weight hc s
    (fun x hx => ⟨(hs x hx).1, (hs x hx).2.1, (hs x hx).2.2.1⟩)
  apply Nat.le_floor
  apply (le_div_iff₀ hρ).mpr
  apply le_of_mul_le_mul_right _ (show 0 < (D : ℝ)+1 by positivity)
  calc
    _ = ∑ _x ∈ s, ρ * ((D : ℝ)+1) := by rw [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ x ∈ s, (↑(D-x.1+1) : ℝ) := by
      apply sum_le_sum
      intro x hx
      rw [Nat.cast_add, Nat.cast_sub (hs x hx).2.1.2.1.1, Nat.cast_one]
      linarith [(hs x hx).2.2.2]
    _ ≤ D := by rw [← Nat.cast_sum]; exact_mod_cast hw
    _ ≤ 1 * ((D : ℝ)+1) := by simp

private theorem prescribed_polar_order (s : Finset ℂ) (q : ℕ) (z : ℂ) (hz : z ∈ s) :
    rootMultiplicity (-z) (∏ w ∈ s, (X+C w)^q) = q := by
  have hn : (∏ w ∈ s, (X+C w)^q) ≠ 0 :=
    (monic_prod_of_monic s _ (fun w _ => (monic_X_add_C w).pow q)).ne_zero
  rw [← s.mul_prod_erase (fun w => (X+C w)^q) hz] at hn ⊢
  rw [rootMultiplicity_mul hn]
  have he : ¬ (∏ w ∈ s.erase z, (X+C w)^q).IsRoot (-z) := by
    rw [IsRoot.def, eval_prod]
    apply prod_ne_zero_iff.mpr
    intro w hw
    rw [eval_pow, eval_add, eval_X, eval_C]
    exact pow_ne_zero _ (fun h => (mem_erase.mp hw).1 (by
      rw [← neg_add_cancel w] at h
      exact (neg_injective (add_right_cancel h)).symm))
  rw [rootMultiplicity_eq_zero he, add_zero]
  simpa using rootMultiplicity_X_sub_C_pow (-z) q

/-- The polar with the prescribed roots, each of order q, realizes a
minimal power at every specified center in degree Hq - q + 1. -/
theorem prescribed_minimal_powers (s : Finset ℂ) (hs : s.Nonempty) (q : ℕ) (hq : 0 < q) :
    ∃ c : ℕ → ℂ, c 0 = 1 ∧ polar (s.card*q) c = ∏ w ∈ s, (X+C w)^q ∧
      ∀ z ∈ s, MinimalAnnihilator (s.card*q) c (s.card*q-q+1)
        (lineAt (some z) ^ (s.card*q-q+1)) := by
  let P := ∏ w ∈ s, (X+C w)^q
  have hm : P.Monic := monic_prod_of_monic s _ (fun w _ => (monic_X_add_C w).pow q)
  have hd : P.natDegree = s.card*q := by
    unfold P
    rw [natDegree_prod_of_monic s _ (fun w _ => (monic_X_add_C w).pow q)]
    simp [natDegree_pow]
  let c := polarInverse (s.card*q) P
  have h0 : c 0 = 1 := by
    have h := hm.coeff_natDegree
    rw [hd] at h
    simp [c, polarInverse, h]
  have he : polar (s.card*q) c = P := polar_inverse hd.le
  refine ⟨c, h0, he, ?_⟩
  intro z hz
  have hc : ∃ j ≤ s.card*q, c j ≠ 0 := ⟨0, Nat.zero_le _, h0 ▸ one_ne_zero⟩
  have hqs : q ≤ s.card*q := Nat.le_mul_of_pos_left q (card_pos.mpr hs)
  apply (minimal_lineAt_pow_iff hc (by omega) (by omega) _).mpr
  rw [he, show s.card*q-(s.card*q-q+1)+1 = q by omega]
  exact prescribed_polar_order s q z hz

/-- For Hρ < 1 and all sufficiently large q the H prescribed single-root
annihilators attain the count H in ambient degree Hq. -/
theorem minimal_pure_attain {H : ℕ} (hH : 0 < H) (h : (H : ℝ) * ρ < 1) :
    ∃ q₀ : ℕ, ∀ q ≥ q₀, ∃ (c : ℕ → ℂ) (t : Finset (ℕ × ℂ[X])),
      0 < q ∧ c 0 = 1 ∧ t.card = H ∧ ∀ x ∈ t, x.2.Monic ∧
        MinimalAnnihilator (H*q) c x.1 x.2 ∧ (centers x.1 x.2).card = 1 ∧
        x.1 = H*q-q+1 ∧ (x.1 : ℝ) ≤ (1-ρ) * ↑(H*q) := by
  obtain ⟨q₀, hq₀⟩ := exists_nat_ge (1 / (1 - (H : ℝ) * ρ))
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ℂ H
  refine ⟨q₀+1, ?_⟩
  intro q hq
  have hq' : 0 < q := by omega
  have hqH : q ≤ H*q := Nat.le_mul_of_pos_left q hH
  have hd : (↑(H*q-q+1) : ℝ) ≤ (1-ρ) * ↑(H*q) := by
    have hq₁ : 1 ≤ (q : ℝ) * (1 - (H : ℝ) * ρ) :=
      (div_le_iff₀ (by linarith : 0 < 1 - (H : ℝ) * ρ)).mp
        (hq₀.trans (Nat.cast_le.mpr (by omega)))
    rw [Nat.cast_add, Nat.cast_sub hqH, Nat.cast_one, Nat.cast_mul]
    linarith
  have hsn : s.Nonempty := card_pos.mp (hs.symm ▸ hH)
  obtain ⟨c, hc, _, ha⟩ := prescribed_minimal_powers s hsn q hq'
  rw [hs] at ha
  let k := H*q-q+1
  let F : ℂ → ℕ × ℂ[X] := fun z => (k, lineAt (some z) ^ k)
  have hk : 0 < k := Nat.succ_pos _
  have hinj : Set.InjOn F ↑s := by
    intro z _ w _ he
    have he' := congrArg (fun x : ℕ × ℂ[X] => centers x.1 x.2) he
    simpa [F, lineAt_pow_centers _ hk] using he'
  refine ⟨c, s.image F, hq', hc, (card_image_of_injOn hinj).trans hs, ?_⟩
  intro x hx
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
  exact ⟨lineAt_pow_monic _ _, ha z hz, by simp [F, lineAt_pow_centers _ hk], rfl, hd⟩

/-- Sharpness at every nonintegral reciprocal, with a prescribed number
of centers H = floor (1 / ρ). -/
theorem minimal_pure_sharp (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hn : (↑⌊1 / ρ⌋₊ : ℝ) ≠ 1 / ρ) :
    let H := ⌊1 / ρ⌋₊
    ∃ q₀ : ℕ, ∀ q ≥ q₀, ∃ (c : ℕ → ℂ) (t : Finset (ℕ × ℂ[X])),
      0 < q ∧ c 0 = 1 ∧ t.card = H ∧ ∀ x ∈ t, x.2.Monic ∧
        MinimalAnnihilator (H*q) c x.1 x.2 ∧ (centers x.1 x.2).card = 1 ∧
        x.1 = H*q-q+1 ∧ (x.1 : ℝ) ≤ (1-ρ) * ↑(H*q) := by
  have hp : 1 ≤ ⌊1 / ρ⌋₊ := Nat.le_floor (by
    rw [Nat.cast_one, le_div_iff₀ hρ, one_mul]
    exact hρ'.le)
  exact minimal_pure_attain hp ((lt_div_iff₀ hρ).mp
    (lt_of_le_of_ne (Nat.floor_le (by positivity)) hn))

end SpechtRankExponents
