module

public import SpechtRankExponents.ThresholdProduct

/-! The maximal admissible fraction and its integer part. -/
@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace SpechtRankExponents

def jetShare (b : P1 → ℝ → ℝ) (y : ℝ) (p : P1) : ℝ :=
  sSup (Set.Icc (0:ℝ) 1 ∩ b p ⁻¹' Set.Iic y)

def allowedLength (b : P1 → ℝ → ℝ) (y : ℝ) (D : ℕ) (p : P1) : ℕ :=
  ⌊D * jetShare b y p⌋₊

variable {b : P1 → ℝ → ℝ} {g y s : ℝ} {p : P1} {D i k : ℕ} {f : ℂ[X]} {c : ℕ → ℂ}
namespace JetProfile

def eligible (hb : JetProfile b g) (hy : y < g) : Finset P1 :=
  (hb.finite y hy).toFinset

theorem mem_eligible (hb : JetProfile b g) (hy : y < g) :
    p ∈ hb.eligible hy ↔ b p 0 ≤ y :=
  Set.Finite.mem_toFinset _

theorem isGreatest_share (hb : JetProfile b g) (hp : b p 0 ≤ y) :
    IsGreatest (Set.Icc (0:ℝ) 1 ∩ b p ⁻¹' Set.Iic y) (jetShare b y p) := by
  have hc : IsCompact (Set.Icc (0:ℝ) 1 ∩ b p ⁻¹' Set.Iic y) :=
    isCompact_Icc.of_isClosed_subset
      ((hb.contin p).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      Set.inter_subset_left
  exact hc.isGreatest_sSup ⟨0,⟨le_rfl,zero_le_one⟩,hp⟩

theorem share_bounds (hb : JetProfile b g) (hy : y < g) (hp : p ∈ hb.eligible hy) :
    0 ≤ jetShare b y p ∧ jetShare b y p < 1 := by
  obtain ⟨⟨h0,h1⟩,he⟩ := (hb.isGreatest_share ((hb.mem_eligible hy).mp hp)).1
  refine ⟨h0,h1.lt_of_ne (fun h => ?_)⟩
  change b p (jetShare b y p) ≤ y at he
  rw [h,hb.top] at he
  exact hy.not_ge he

theorem value_le_iff (hb : JetProfile b g) (hy : y < g) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    b p s ≤ y ↔ p ∈ hb.eligible hy ∧ s ≤ jetShare b y p := by
  constructor
  · intro h
    have hp := (hb.mono p ⟨le_rfl,zero_le_one⟩ hs hs.1).trans h
    exact ⟨(hb.mem_eligible hy).mpr hp,(hb.isGreatest_share hp).2 ⟨hs,h⟩⟩
  rintro ⟨hp,h⟩
  obtain ⟨ht,hv⟩ := (hb.isGreatest_share ((hb.mem_eligible hy).mp hp)).1
  exact (hb.mono p hs ht h).trans hv

theorem length_bound (hb : JetProfile b g) (hy : y < g) (D : ℕ) (hp : p ∈ hb.eligible hy) :
    (allowedLength b y D p : ℝ) ≤ D * jetShare b y p :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hb.share_bounds hy hp).1)

theorem length_lt (hb : JetProfile b g) (hy : y < g) (hD : 0 < D) (hp : p ∈ hb.eligible hy) :
    allowedLength b y D p < D := by
  have hu := (hb.length_bound hy D hp).trans_lt
    (mul_lt_of_lt_one_right (by positivity : (0:ℝ) < D) (hb.share_bounds hy hp).2)
  exact_mod_cast hu

theorem value_grid_iff (hb : JetProfile b g) (hy : y < g) (hD : 0 < D) (hi : i ≤ D) :
    b p ((i : ℝ) / D) ≤ y ↔ p ∈ hb.eligible hy ∧ i ≤ allowedLength b y D p := by
  rw [hb.value_le_iff hy (nat_div_mem_unit hD hi),div_le_iff₀ (by positivity : (0:ℝ) < D),
    mul_comm]
  exact ⟨fun h => ⟨h.1,Nat.le_floor h.2⟩,fun h =>
    ⟨h.1,(Nat.cast_le.mpr h.2).trans (hb.length_bound hy D h.1)⟩⟩

theorem finite_monic_sublevel (hb : JetProfile b g) (hy : y < g) (D : ℕ) (c : ℕ → ℂ) :
    {x : ℕ × ℂ[X] | 0 < x.1 ∧ x.2.Monic ∧ Annihilates D c x.1 x.2 ∧
      ∀ p ∈ centers x.1 x.2, b p ((ordAt x.1 x.2 p : ℝ) / D) ≤ y}.Finite := by
  apply (finite_monic_bounded D (hb.eligible hy)).subset
  rintro x ⟨hx,hm,ha,hl⟩
  refine ⟨ha.1,hm,ha.2.1,?_⟩
  intro p hp
  exact ((hb.value_grid_iff hy (hx.trans_le ha.1)
    ((ordAt_le_degree hm.ne_zero ha.2.1 p).trans ha.1)).mp (hl p hp)).1

theorem divides_product (hb : JetProfile b g) (hy : y < g)
    (hk : 0 < k) (hf : f ≠ 0) (ha : Annihilates D c k f)
    (hl : ∀ p ∈ centers k f, b p ((ordAt k f p : ℝ) / D) ≤ y) :
    FormDvd k f (∑ p ∈ hb.eligible hy, allowedLength b y D p)
      (centerProduct (hb.eligible hy) (allowedLength b y D)) := by
  have hv (p : P1) (hp : p ∈ centers k f) :=
    (hb.value_grid_iff hy (hk.trans_le ha.1)
      ((ordAt_le_degree hf ha.2.1 p).trans ha.1)).mp (hl p hp)
  exact formDvd_centerProduct hf ha.2.1 (fun _ h => (hv _ h).1) (fun _ h => (hv _ h).2)

theorem total_length_le (hb : JetProfile b g) (hy : y < g) (D : ℕ) :
    (↑(∑ p ∈ hb.eligible hy, allowedLength b y D p) : ℝ) ≤
      D * (∑ p ∈ hb.eligible hy, jetShare b y p) := by
  rw [Nat.cast_sum,Finset.mul_sum]
  exact sum_le_sum (fun _ hp => hb.length_bound hy D hp)

/-- The next order at every eligible centre suffices to cover the dimension
when the real shares reach one. No perturbation of the threshold is needed. -/
theorem cover_dimension (hb : JetProfile b g) (hy : y < g) (D : ℕ)
    (hs : 1 ≤ ∑ p ∈ hb.eligible hy, jetShare b y p) :
    D + 1 ≤ ∑ p ∈ hb.eligible hy, (allowedLength b y D p + 1) := by
  have hne : (hb.eligible hy).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at hs
    exact one_pos.not_ge hs
  have hl : (D:ℝ) < ↑(∑ p ∈ hb.eligible hy, (allowedLength b y D p + 1)) := by
    apply lt_of_le_of_lt (le_mul_of_one_le_right (Nat.cast_nonneg D) hs)
    rw [Finset.mul_sum,Nat.cast_sum]
    refine sum_lt_sum_of_nonempty hne fun p _ => ?_
    rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  exact Nat.succ_le_of_lt (by exact_mod_cast hl)

end JetProfile
end SpechtRankExponents
