module

public import InvariantTensorRank.Packing
public import InvariantTensorRank.Taylor

@[expose] public section

/-! A finite family of bounded-order Taylor tests works simultaneously for all
nonarchimedean absolute values bounded on the polynomial ring. -/

open MvPolynomial
noncomputable section

namespace InvariantTensorRank

universe w

variable {K σ ι : Type*} [Field K] [Fintype σ]
variable {f : ι → MvPolynomial σ K} {s : ι → ℕ}

namespace Test

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- An entire old span is small, for every choice of the endpoint of the line. -/
theorem old_span (V : Test σ K Γ) (ξ : σ → K) {t A q D : ℕ} (hA : 0 < A)
    {F : Finset ι} {r : Γ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hold : ∀ i ∈ F, V.controls r t A (f i) (s i))
    (hd : ∀ i ∈ F, s i ∣ D) :
    packets f s q D F ≤ V.ball ξ (r ^ (t * A)) (r ^ (t * (q * D)))
      (pow_pos hr _) (pow_nonneg hr.le _) := by
  apply iSup_le
  intro i
  apply iSup_le
  intro hi
  rintro _ ⟨p, _, rfl⟩
  change V.weight ξ (r ^ (t * A)) ((f i) ^ (q * D / s i) * p) ≤ _
  have hc : 0 < r ^ (t * A) := pow_pos hr _
  rw [weight_mul _ _ hc, weight_pow _ _ hc]
  have hn := (zero_le : 0 ≤ V.v (f i)).trans (V.le_weight ξ hc _)
  refine (mul_le_of_le_one_right (pow_nonneg hn _)
    (V.weight_le ξ hc (pow_le_one₀ hr.le hr1) _)).trans ?_
  refine (pow_le_pow_left₀ hn (V.weight_upper ξ hr hr1 hA (hold i hi)) _).trans ?_
  rw [← pow_mul, mul_assoc, Nat.mul_div_cancel' (dvd_mul_of_dvd_right (hd i hi) q)]

/-- Each nonzero element of the new packet is detected by at least one line.
The line is allowed to depend on the multiplier. -/
theorem new_packet [Infinite K] (V : Test σ K Γ) {g : MvPolynomial σ K}
    {t A q D m : ℕ} (ht : 0 < t) (hq : t * A * Fintype.card σ < q)
    (hD : 0 < D) (hm : m ∣ D)
    {r : Γ} (hr : 0 < r) (hr1 : r ≤ 1) (hnew : r ^ ((t - 1) * m) < V.v g)
    {p : MvPolynomial σ K} (hp : p ∈ restrictDegree σ K D) (hp0 : p ≠ 0) :
    ∃ ξ : σ → K, r ^ (t * (q * D)) <
      V.weight ξ (r ^ (t * A)) (g ^ (q * D / m) * p) := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : σ → K, eval ξ p ≠ 0 := by
    by_contra! h
    exact hp0 (MvPolynomial.funext fun ξ => by simpa using h ξ)
  refine ⟨ξ, ?_⟩
  have hc : 0 < r ^ (t * A) := pow_pos hr _
  have hmul : m * (q * D / m) = q * D := Nat.mul_div_cancel' (dvd_mul_of_dvd_right hm q)
  have hpos : q * D / m ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hmul
    exact (Nat.mul_pos (by omega) hD).ne hmul
  rw [weight_mul _ _ hc, weight_pow _ _ hc]
  have hlt := pow_lt_pow_left₀ (hnew.trans_le (V.le_weight ξ hc _))
    (pow_nonneg hr.le _) hpos
  have hlow := V.weight_lower ξ hc (pow_le_one₀ hr.le hr1) hp hξ
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hlt (pow_pos hc _)
    |>.trans_le (mul_le_mul_of_nonneg_left hlow (pow_nonneg
      ((zero_le : 0 ≤ V.v g).trans (V.le_weight ξ hc _)) _)))
  rw [← pow_mul, ← pow_mul, ← pow_add, mul_assoc (t - 1), hmul]
  apply pow_le_pow_of_le_one hr.le hr1
  rw [← mul_assoc (t * A) (Fintype.card σ)]
  have eq : t * (q * D) = (t - 1) * (q * D) + q * D := by
    rw [← Nat.succ_mul, show (t - 1).succ = t by omega]
  rw [eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hq.le) _

end Test

/-- One finite family of bounded-order Taylor tests controls all the forms,
with relative loss `1/t`. The choice of family precedes the absolute value and
the radius. The forms need only have degree at most their assigned size. -/
theorem finite_approximation [Infinite K] [Nonempty ι]
    (f : ι → MvPolynomial σ K) (s : ι → ℕ)
    (hf : ∀ i, f i ≠ 0) (hs : ∀ i, (f i).totalDegree ≤ s i)
    (hpos : ∀ i, 0 < s i) {t A : ℕ} (ht : 0 < t) (hA : 0 < A) :
    ∃ F : Finset ι, F.Nonempty ∧ ∀ (Γ : Type w) [LinearOrderedCommGroupWithZero Γ] (V : Test σ K Γ) (r : Γ), 0 < r → r ≤ 1 →
      (∀ i ∈ F, V.controls r t A (f i) (s i)) →
        ∀ j, V.v (f j) ≤ r ^ ((t - 1) * s j) := by
  classical
  let q := t * A * Fintype.card σ + 1
  let done := fun F : Finset ι => ∀ (Γ : Type w) [LinearOrderedCommGroupWithZero Γ] (V : Test σ K Γ) (r : Γ), 0 < r → r ≤ 1 →
    (∀ i ∈ F, V.controls r t A (f i) (s i)) →
      ∀ j, V.v (f j) ≤ r ^ ((t - 1) * s j)
  suffices ∃ F, done F by
    obtain ⟨F, hF⟩ := this
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨insert i F, Finset.insert_nonempty .., fun Γ inst V r hr hr1 hold =>
      hF Γ V r hr hr1 (fun j hj => hold j (Finset.mem_insert_of_mem hj))⟩
  apply finite_packing f s hf hs q done
  intro F hF
  unfold done at hF
  push Not at hF
  obtain ⟨Γ, inst, V, r, hr, hr1, hold, j, hnew⟩ := hF
  refine ⟨j, s j * ∏ i ∈ F, s i, Nat.mul_pos (hpos _) (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (hpos i).ne')), ?_⟩
  intro D hD hd
  have hj : s j ∣ D := dvd_trans (dvd_mul_right ..) hd
  have hi (i) (h : i ∈ F) : s i ∣ D :=
    dvd_trans (Finset.dvd_prod_of_mem s h) (dvd_trans (dvd_mul_left ..) hd)
  apply Submodule.disjoint_def.mpr
  rintro _ hx ⟨p, hp, rfl⟩
  by_cases hp0 : p = 0
  · simp [hp0]
  obtain ⟨ξ, hξ⟩ := V.new_packet (A := A) (q := q) ht (Nat.lt_succ_self _) hD hj
    hr hr1 hnew hp hp0
  exact (hξ.not_ge (V.old_span ξ hA hr hr1 hold hi hx)).elim

end InvariantTensorRank
