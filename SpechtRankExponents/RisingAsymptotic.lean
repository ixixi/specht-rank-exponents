module

public import SpechtRankExponents.TruncDrop
public import SpechtRankExponents.RisingExamples

/-! Consequences for normalized logarithms, including the two
specializations with rational coefficients. -/
@[expose] public section
noncomputable section
open Finset Filter Polynomial
open scoped Classical Topology

namespace SpechtRankExponents

variable {Ω : Type*}

/-- Prefix limits and the consequences of a strict decrease. The first
estimate is uniform over all truncations and admissible parameters,
including the case of oscillating relative length. -/
structure TruncationLaw (b : Ω → P1 → ℝ → ℝ) (g : Ω → ℝ) (d : ℕ → ℕ)
    (V : ℕ → (ℕ → ℂ) → ℝ) : Prop where
  profiles : JetEnvelope b g
  uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ J ≤ d n, ∀ L u v : ℂ,
    L * rising u (J+1) * rising v J * rising (v-u) J ≠ 0 →
    |V n (risingSeq L u v J) - prefixMax (V n) J| < ε
  same_size : ∀ {j : ℕ → ℕ}, (∀ᶠ n in atTop, j n ≤ d n) → ∀ {L u v : ℕ → ℂ},
    (∀ᶠ n in atTop,
      L n * rising (u n) (j n+1) * rising (v n) (j n) * rising (v n-u n) (j n) ≠ 0) →
    Tendsto (fun n => V n (risingSeq (L n) (u n) (v n) (j n)) - prefixMax (V n) (j n))
      atTop (𝓝 0)
  prefix_limits : ∀ {j : ℕ → ℕ} {s : ℝ}, (∀ᶠ n in atTop, j n ≤ d n) →
    Tendsto (fun n => (j n : ℝ) / d n) atTop (𝓝 s) →
    Tendsto (fun n => prefixMax (V n) (j n)) atTop (𝓝 (prefixGamma b s)) ∧
    Tendsto (fun n => sSup (prefixValues (V n) (d n) (j n))) atTop (𝓝 (prefixGamma b s))
  rising_limit : ∀ {j : ℕ → ℕ} {s : ℝ}, (∀ᶠ n in atTop, j n ≤ d n) →
    Tendsto (fun n => (j n : ℝ) / d n) atTop (𝓝 s) → ∀ {L u v : ℕ → ℂ},
    (∀ᶠ n in atTop,
      L n * rising (u n) (j n+1) * rising (v n) (j n) * rising (v n-u n) (j n) ≠ 0) →
    Tendsto (fun n => V n (risingSeq (L n) (u n) (v n) (j n))) atTop (𝓝 (prefixGamma b s))
  full : ∀ {L u v : ℕ → ℂ}, (∀ᶠ n in atTop,
    L n * rising (u n) (d n+1) * rising (v n) (d n) * rising (v n-u n) (d n) ≠ 0) →
    Tendsto (fun n => V n (risingSeq (L n) (u n) (v n) (d n))) atTop (𝓝 (⨆ φ, g φ))
  drop : ∀ {j : ℕ → ℕ} {s z : ℝ}, (∀ᶠ n in atTop, j n ≤ d n) →
    Tendsto (fun n => (j n : ℝ) / d n) atTop (𝓝 s) → z < prefixGamma b s →
    ∃ φ : Ω, ∃ y : ℝ, z < y ∧ y < b φ (some 0) s ∧
    ∃ η : ℝ, 0 < η ∧ ∃ r : ℕ, ∀ᶠ n in atTop, ∃ k : ℕ, ∃ f : ℂ[X],
      f ≠ 0 ∧ k ≤ d n ∧ (k:ℝ) ≤ (1-η)*d n ∧ (centers k f).card ≤ r ∧
      (∀ p ∈ centers k f, b φ p ((ordAt k f p:ℝ)/d n) ≤ y) ∧
      ∀ c : ℕ → ℂ, c (j n) ≠ 0 → (∀ i, j n < i → i ≤ d n → c i = 0) → V n c ≤ z →
        Annihilates (d n) c k f ∧ ordAt k f (some 0) ≤ j n ∧
        d n - j n < k - ordAt k f (some 0)

variable {b : Ω → P1 → ℝ → ℝ} {g : Ω → ℝ} {d j : ℕ → ℕ}
  {V : ℕ → (ℕ → ℂ) → ℝ} {s : ℝ}

theorem JetEnvelope.truncation [Nonempty Ω] (hb : JetEnvelope b g) (hd : Tendsto d atTop atTop)
    (hV : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, VariationalError b (d n) (V n) ε) :
    TruncationLaw b g d V :=
  ⟨hb, fun _ => hb.trunc_uniform hd hV, hb.trunc_same_size hd hV,
    hb.prefix_limits hd hV, hb.rising_limit hd hV, hb.rising_full hd hV,
    hb.strict_drop hd hV⟩

def reciprocalPrefix (J i : ℕ) : ℂ := if i ≤ J then 1 / (i+1:ℂ) else 0

def catalanPrefix (J i : ℕ) : ℂ := if i ≤ J then ((2*i).choose i:ℂ) / (i+1:ℂ) else 0

theorem reciprocalPrefix_eq : reciprocalPrefix = risingSeq 1 1 2 := by
  funext J i
  by_cases hi : i ≤ J
  · exact (ite_eq_left hi).trans (risingSeq_harmonic hi).symm
  simp [reciprocalPrefix,risingSeq,hi]

theorem catalanPrefix_eq : catalanPrefix = risingSeq 4 (1/2) 2 := by
  funext J i
  by_cases hi : i ≤ J
  · exact (ite_eq_left hi).trans (risingSeq_catalan hi).symm
  simp [catalanPrefix,risingSeq,hi]

theorem TruncationLaw.examples (h : TruncationLaw b g d V)
    (hj : ∀ᶠ n in atTop, j n ≤ d n)
    (hs : Tendsto (fun n => (j n : ℝ) / d n) atTop (𝓝 s)) :
    Tendsto (fun n => V n (reciprocalPrefix (j n))) atTop (𝓝 (prefixGamma b s)) ∧
    Tendsto (fun n => V n (catalanPrefix (j n))) atTop (𝓝 (prefixGamma b s)) := by
  rw [reciprocalPrefix_eq,catalanPrefix_eq]
  exact ⟨h.rising_limit hj hs (L := fun _ => 1) (u := fun _ => 1) (v := fun _ => 2)
      (Eventually.of_forall fun n => rising_harmonic_admissible (j n)),
    h.rising_limit hj hs (L := fun _ => 4) (u := fun _ => 1/2) (v := fun _ => 2)
      (Eventually.of_forall fun n => rising_catalan_admissible (j n))⟩

theorem TruncationLaw.examples_full (h : TruncationLaw b g d V) :
    Tendsto (fun n => V n (reciprocalPrefix (d n))) atTop (𝓝 (⨆ φ, g φ)) ∧
    Tendsto (fun n => V n (catalanPrefix (d n))) atTop (𝓝 (⨆ φ, g φ)) := by
  rw [reciprocalPrefix_eq,catalanPrefix_eq]
  exact ⟨h.full (L := fun _ => 1) (u := fun _ => 1) (v := fun _ => 2)
      (Eventually.of_forall fun n => rising_harmonic_admissible (d n)),
    h.full (L := fun _ => 4) (u := fun _ => 1/2) (v := fun _ => 2)
      (Eventually.of_forall fun n => rising_catalan_admissible (d n))⟩

end SpechtRankExponents
