module

public import SpechtRankExponents.TruncCost
public import Mathlib.Topology.Algebra.Order.Field

/-! Finite-size variational identities for prefixes and uniform
approximation for truncated rising factorial ratios. -/
@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical Topology

namespace SpechtRankExponents
variable {Ω : Type*}

/-- The three profile properties used below. The single-point case uses
a singleton cover and needs no spectral uniformity. -/
structure JetEnvelope (b : Ω → P1 → ℝ → ℝ) (g : Ω → ℝ) : Prop where
  profile : ∀ φ, JetProfile (b φ) (g φ)
  shares : ∀ φ y, ∀ hy : y < g φ,
    (∑ p ∈ (profile φ).eligible hy, jetShare (b φ) y p) < 1
  net : ∀ ε : ℝ, 0 < ε → ∃ S : Finset Ω, ∀ ψ, ∃ φ ∈ S, ∀ p, ∀ s ∈ Set.Icc (0:ℝ) 1,
    b ψ p s ≤ b φ p s + ε

theorem JetProfile.singleton_envelope {b : P1 → ℝ → ℝ} {g : ℝ} (h : JetProfile b g)
    (hs : ∀ y, ∀ hy : y < g, (∑ p ∈ h.eligible hy, jetShare b y p) < 1) :
    JetEnvelope (fun _ : Unit => b) (fun _ => g) :=
  ⟨fun _ => h, fun _ => hs, fun _ hε => ⟨{()}, fun _ =>
    ⟨(), by simp, fun _ _ _ => le_add_of_nonneg_right hε.le⟩⟩⟩

def prefixGamma (b : Ω → P1 → ℝ → ℝ) (s : ℝ) : ℝ := ⨆ φ, b φ (some 0) s

def prefixMax (v : (ℕ → ℂ) → ℝ) (J : ℕ) : ℝ :=
  (range (J+1)).sup' (nonempty_range_iff.mpr (by omega)) (fun j => v (central j))

theorem prefixMax_le_iff {v : (ℕ → ℂ) → ℝ} {J : ℕ} {y : ℝ} :
    prefixMax v J ≤ y ↔ ∀ j ≤ J, v (central j) ≤ y := by
  simp only [prefixMax, sup'_le_iff, mem_range, Nat.lt_succ_iff]

namespace JetEnvelope
variable {b : Ω → P1 → ℝ → ℝ} {g : Ω → ℝ} {s : ℝ}
  {D J : ℕ} {c : ℕ → ℂ}

theorem bounded (hb : JetEnvelope b g) : BddAbove (Set.range g) := by
  obtain ⟨S, hS⟩ := hb.net 1 one_pos
  obtain ⟨M, hM⟩ := (S.finite_toSet.image g).bddAbove
  refine ⟨M+1, ?_⟩
  rintro _ ⟨ψ, rfl⟩
  obtain ⟨φ, hφ, h⟩ := hS ψ
  have he := h (some 0) 1 ⟨zero_le_one, le_rfl⟩
  rw [(hb.profile ψ).top, (hb.profile φ).top] at he
  exact he.trans (add_le_add_left (hM ⟨φ, hφ, rfl⟩) _)

theorem le_gamma (hb : JetEnvelope b g) (hs : s ∈ Set.Icc (0:ℝ) 1) (ψ : Ω) :
    b ψ (some 0) s ≤ prefixGamma b s := by
  refine le_ciSup (f := fun φ => b φ (some 0) s) ?_ ψ
  obtain ⟨M, hM⟩ := hb.bounded
  refine ⟨M, ?_⟩
  rintro _ ⟨φ, rfl⟩
  exact ((hb.profile φ).mono _ hs ⟨zero_le_one, le_rfl⟩ hs.2).trans
    (((hb.profile φ).top _).le.trans (hM (Set.mem_range_self φ)))

theorem gamma_one (hb : JetEnvelope b g) : prefixGamma b 1 = ⨆ φ, g φ := by
  simp only [prefixGamma, fun φ => (hb.profile φ).top]

theorem cost_le_sup (hb : JetEnvelope b g) (hD : 0 < D) (c : ℕ → ℂ) (ψ : Ω) :
    jetCost (b ψ) D c ≤ ⨆ φ, jetCost (b φ) D c := by
  refine le_ciSup (f := fun φ => jetCost (b φ) D c) ?_ ψ
  obtain ⟨M, hM⟩ := hb.bounded
  refine ⟨M, ?_⟩
  rintro _ ⟨φ, rfl⟩
  exact (jetCost_le_top (hb.profile φ) hD c).trans (hM (Set.mem_range_self φ))

variable [Nonempty Ω]

theorem sup_tail_le (hb : JetEnvelope b g) (hD : 0 < D) (hj : J ≤ D)
    (ht : ∀ i, J < i → i ≤ D → c i = 0) :
    (⨆ φ, jetCost (b φ) D c) ≤ prefixGamma b ((min (J+1) D : ℕ) / (D : ℝ)) :=
  ciSup_le fun φ => ((hb.profile φ).tail_cost_le hD hj ht).trans
    (hb.le_gamma (nat_div_mem_unit hD (min_le_right _ _)) φ)

/-- Maximizing over individual coefficients gives the same answer as
maximizing over all nonzero linear combinations in the prefix. -/
theorem sup_prefix_exact (hb : JetEnvelope b g) (hD : 0 < D) (hj : J ≤ D) :
    prefixMax (fun c => ⨆ φ, jetCost (b φ) D c) J =
      prefixGamma b ((min (J+1) D : ℕ) / (D : ℝ)) := by
  apply le_antisymm
  · apply prefixMax_le_iff.mpr
    intro i hi
    exact hb.sup_tail_le hD hj (fun l hl _ => by simp [central, show l ≠ i by omega])
  apply ciSup_le
  intro φ
  rw [← (hb.profile φ).prefix_exact (hb.shares φ) hD hj]
  apply sup'_le
  intro i hi
  exact (hb.cost_le_sup hD (central i) φ).trans (le_sup' (fun j => ⨆ ω, jetCost (b ω) D (central j)) hi)

/-- Uniform in the truncation index, the three parameters and the
ambient degree once it passes a fixed threshold. -/
theorem rising_uniform (hb : JetEnvelope b g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ J ≤ D, ∀ L u v : ℂ,
      L * rising u (J+1) * rising v J * rising (v-u) J ≠ 0 →
      |(⨆ φ, jetCost (b φ) D (risingSeq L u v J)) -
        prefixGamma b ((min (J+1) D : ℕ) / (D : ℝ))| < ε := by
  obtain ⟨S, hS⟩ := hb.net (ε/3) (by positivity)
  have hall : ∀ᶠ D : ℕ in atTop, ∀ φ ∈ S, ∀ J ≤ D, ∀ L u v : ℂ,
      L * rising u (J+1) * rising v J * rising (v-u) J ≠ 0 →
      jetCost (b φ) D (risingSeq L u v J) ≤ g φ - ε/3 →
      b φ (some 0) ((min (J+1) D : ℕ) / (D : ℝ)) ≤ jetCost (b φ) D (risingSeq L u v J) := by
    apply (eventually_all_finset S).mpr
    intro φ _
    have hy : g φ - ε/3 < g φ := by linarith
    exact eventually_atTop.2 ((hb.profile φ).rising_cost_lower hy (hb.shares φ _ hy))
  filter_upwards [hall, eventually_gt_atTop 0] with D hd hD J hj L u v hadm
  let c := risingSeq L u v J
  let t : ℝ := (min (J+1) D : ℕ) / (D : ℝ)
  have ht : t ∈ Set.Icc (0:ℝ) 1 := nat_div_mem_unit hD (min_le_right _ _)
  have hu : (⨆ φ, jetCost (b φ) D c) ≤ prefixGamma b t :=
    hb.sup_tail_le hD hj (fun i hi _ => by simp [c, risingSeq, not_le.mpr hi])
  have hl : prefixGamma b t ≤ (⨆ φ, jetCost (b φ) D c) + 2 * ε/3 := by
    apply ciSup_le
    intro ψ
    obtain ⟨φ, hφ, h⟩ := hS ψ
    have hp := h (some 0) t ht
    have hc := hb.cost_le_sup hD c φ
    by_cases hlow : jetCost (b φ) D c ≤ g φ - ε/3
    · have he : b φ (some 0) t ≤ jetCost (b φ) D c := hd φ hφ J hj L u v hadm hlow
      linarith
    · have he : b φ (some 0) t ≤ g φ :=
        ((hb.profile φ).mono _ ht ⟨zero_le_one, le_rfl⟩ ht.2).trans_eq ((hb.profile φ).top _)
      linarith
  change |(⨆ φ, jetCost (b φ) D c) - prefixGamma b t| < ε
  rw [abs_lt]
  constructor <;> linarith

end JetEnvelope
end SpechtRankExponents
