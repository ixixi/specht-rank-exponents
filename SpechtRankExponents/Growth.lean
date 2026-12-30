module

public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Growth in the next homogeneous degree of a subspace of binary forms. -/
@[expose] public section
noncomputable section
open Polynomial Module
namespace SpechtRankExponents

variable {K : Type*} [Field K] {j : ℕ} {U : Submodule K K[X]}

theorem growth_mem_degreeLE {p : K[X]} : p ∈ degreeLE K j ↔ p.natDegree ≤ j := by
  rw [mem_degreeLE, natDegree_le_iff_degree_le]

theorem growth_finite_degreeLE (K : Type*) [Field K] (j : ℕ) :
    FiniteDimensional K (degreeLE K j) := by
  rw [← degreeLT_succ_eq_degreeLE]
  infer_instance

theorem growth_finrank_degreeLE (K : Type*) [Field K] (j : ℕ) :
    finrank K (degreeLE K j) = j + 1 := by
  rw [← degreeLT_succ_eq_degreeLE,
    finrank_eq_card_basis (degreeLT.basis K (j + 1)), Fintype.card_fin]

/-- Dehomogenized multiplication by the space of linear forms. -/
def nextPiece (U : Submodule K K[X]) : Submodule K K[X] :=
  U ⊔ U.map (LinearMap.mul K K[X] X)

/-- The forms whose two linear multiples belong to the given space. -/
def prevPiece (U : Submodule K K[X]) : Submodule K K[X] :=
  U ⊓ U.comap (LinearMap.mul K K[X] X)

theorem nextPiece_le (h : U ≤ degreeLE K j) :
    nextPiece U ≤ degreeLE K ↑(j + 1 : ℕ) := by
  refine sup_le ?_ ?_
  · intro f hf
    exact growth_mem_degreeLE.mpr ((growth_mem_degreeLE.mp (h hf)).trans (Nat.le_succ _))
  · rintro _ ⟨f, hf, rfl⟩
    change X * f ∈ degreeLE K ↑(j + 1 : ℕ)
    apply growth_mem_degreeLE.mpr
    by_cases h0 : f = 0
    · simp [h0]
    rw [natDegree_X_mul h0]
    exact Nat.succ_le_succ (growth_mem_degreeLE.mp (h hf))

theorem prevPiece_le (h : U ≤ degreeLE K ↑(j + 1 : ℕ)) :
    prevPiece U ≤ degreeLE K j := by
  intro f hf
  by_cases h0 : f = 0
  · simp [h0]
  have hg : (X * f).natDegree ≤ j + 1 := growth_mem_degreeLE.mp (h hf.2)
  rw [natDegree_X_mul h0] at hg
  exact growth_mem_degreeLE.mpr (Nat.le_of_succ_le_succ hg)

theorem next_prevPiece_le (U : Submodule K K[X]) : nextPiece (prevPiece U) ≤ U :=
  sup_le inf_le_left (Submodule.map_le_iff_le_comap.mpr inf_le_right)

theorem finrank_next_add_prev (U : Submodule K K[X]) [FiniteDimensional K U] :
    finrank K (nextPiece U) + finrank K (prevPiece U) = finrank K U + finrank K U := by
  let T : K[X] →ₗ[K] K[X] := LinearMap.mul K K[X] X
  have inj : Function.Injective T := fun _ _ h => mul_left_cancel₀ X_ne_zero h
  have hr (V : Submodule K K[X]) : finrank K (V.map T) = finrank K V :=
    (Submodule.equivMapOfInjective T inj V).finrank_eq.symm
  have hm := Submodule.finrank_sup_add_finrank_inf_eq (U.map T) U
  rw [sup_comm, Submodule.map_inf_eq_map_inf_comap, hr, hr] at hm
  exact hm

/-- Even without the gcd condition the dimension increases strictly.
Otherwise every power of X would preserve a nonzero bounded space. -/
theorem finrank_lt_nextPiece (h : U ≤ degreeLE K j) (hne : U ≠ ⊥) :
    finrank K U < finrank K (nextPiece U) := by
  have := growth_finite_degreeLE K (j + 1)
  have := Submodule.finiteDimensional_of_le (nextPiece_le h)
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge le_sup_left ?_)
  intro hs
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have all (n : ℕ) : X ^ n * p ∈ U := by
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact hs (show X * (X ^ n * p) ∈ nextPiece U from
        (show U.map (LinearMap.mul K K[X] X) ≤ nextPiece U from le_sup_right)
          ⟨_, ih, rfl⟩)
  have hn := growth_mem_degreeLE.mp (h (all (j + 1)))
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hp0, natDegree_X_pow] at hn
  omega

/-- Equality in the one-dimensional growth bound recovers the original
space as the two linear multiples of its predecessor, unless it is a line. -/
theorem next_prevPiece_eq_of_small_growth (h : U ≤ degreeLE K j)
    (hr : 1 < finrank K U) (hs : finrank K (nextPiece U) ≤ finrank K U + 1) :
    nextPiece (prevPiece U) = U := by
  have := growth_finite_degreeLE K j
  have := Submodule.finiteDimensional_of_le h
  have he := finrank_next_add_prev U
  have hne : prevPiece U ≠ ⊥ := by
    intro heq
    rw [heq, finrank_bot] at he
    omega
  have hv : prevPiece U ≤ degreeLE K j :=
    (show prevPiece U ≤ U from inf_le_left).trans h
  have hlt := finrank_lt_nextPiece hv hne
  exact Submodule.eq_of_le_of_finrank_le (next_prevPiece_le U) (by omega)

/-- A largest-degree term of the successor must come from a member of
the old space attaining its degree bound. -/
theorem exists_degree_of_nextPiece (h : U ≤ degreeLE K j)
    {p : K[X]} (hp : p ∈ nextPiece U) (hd : p.natDegree = j + 1) :
    ∃ q ∈ U, q ≠ 0 ∧ q.natDegree = j := by
  obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hp
  change (a + X * b).natDegree = j + 1 at hd
  have ha' := growth_mem_degreeLE.mp (h ha)
  have hb' := growth_mem_degreeLE.mp (h hb)
  have h0 : b ≠ 0 := by
    intro heq
    simp only [heq, mul_zero, add_zero] at hd
    omega
  have he := natDegree_add_le a (X * b)
  rw [hd, natDegree_X_mul h0] at he
  exact ⟨b, hb, h0, by omega⟩

theorem dvd_of_mem_nextPiece {p q : K[X]} (hd : ∀ f ∈ U, p ∣ f)
    (hq : q ∈ nextPiece U) : p ∣ q := by
  obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hq
  exact dvd_add (hd _ ha) (dvd_mul_of_dvd_right (hd _ hb) X)

/-- A proper subspace without a common homogeneous factor grows by at
least two. An element of degree exactly j rules out the point at infinity.
The argument works over an arbitrary field. -/
theorem finrank_add_two_le_nextPiece (h : U < degreeLE K j)
    (hmax : ∃ p ∈ U, p ≠ 0 ∧ p.natDegree = j)
    (hcop : ∀ q : K[X], (∀ p ∈ U, q ∣ p) → q.natDegree = 0) :
    finrank K U + 2 ≤ finrank K (nextPiece U) := by
  induction j generalizing U with
  | zero =>
    obtain ⟨p, hp, hp0, _⟩ := hmax
    have := growth_finite_degreeLE K 0
    have := Submodule.finiteDimensional_of_le h.le
    have hl := Submodule.finrank_lt_finrank_of_lt h
    have hr := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem p U).mpr hp)
    rw [growth_finrank_degreeLE] at hl
    rw [finrank_span_singleton hp0] at hr
    omega
  | succ j ih =>
    obtain ⟨p, hp, hp0, hpd⟩ := hmax
    have := growth_finite_degreeLE K (j + 1)
    have := Submodule.finiteDimensional_of_le h.le
    have hr : 1 < finrank K U := by
      by_contra! hs
      have hline : Submodule.span K {p} = U := by
        apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem p U).mpr hp)
        rwa [finrank_span_singleton hp0]
      have hdeg : p.natDegree = 0 := by
        apply hcop
        rw [← hline]
        intro f hf
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
        rw [smul_eq_C_mul]
        exact dvd_mul_left _ _
      omega
    by_contra! hsmall
    have heq := next_prevPiece_eq_of_small_growth h.le hr (by omega)
    have hrank := finrank_next_add_prev U
    have hv := prevPiece_le h.le
    have hne : prevPiece U ≠ ⊥ := by
      intro hz
      rw [hz, finrank_bot] at hrank
      omega
    have hlt := finrank_lt_nextPiece hv hne
    rw [heq] at hlt
    have hvlt : prevPiece U < degreeLE K j := by
      have hl := Submodule.finrank_lt_finrank_of_lt h
      rw [growth_finrank_degreeLE] at hl
      apply lt_of_le_of_ne hv
      intro he
      rw [he, growth_finrank_degreeLE] at hlt
      omega
    have hm := exists_degree_of_nextPiece hv (show p ∈ nextPiece (prevPiece U) by
      rwa [heq]) hpd
    have hc : ∀ q : K[X], (∀ f ∈ prevPiece U, q ∣ f) → q.natDegree = 0 := by
      intro q hq
      apply hcop
      rw [← heq]
      exact fun _ hf => dvd_of_mem_nextPiece hq hf
    have hi := ih hvlt hm hc
    rw [heq] at hi
    omega

/-- A graded family reaches the entire ambient space after at most
the initial codimension many steps. -/
theorem degreeLE_le_of_growth (W : ℕ → Submodule K K[X]) (j c : ℕ)
    (hb : ∀ n ≥ j, W n ≤ degreeLE K n)
    (hm : ∀ n ≥ j, ∃ p ∈ W n, p ≠ 0 ∧ p.natDegree = n)
    (hd : ∀ n ≥ j, ∀ q : K[X], (∀ p ∈ W n, q ∣ p) → q.natDegree = 0)
    (hw : ∀ n ≥ j, nextPiece (W n) ≤ W (n + 1))
    (hj : j ≤ c) (hrank : j + 1 ≤ finrank K (W j) + (c - j)) :
    degreeLE K c ≤ W c := by
  have hdim (n : ℕ) (hn : j ≤ n) (hnc : n ≤ c) :
      n + 1 ≤ finrank K (W n) + (c - n) := by
    induction n, hn using Nat.le_induction with
    | base => exact hrank
    | succ n hn ih =>
      have := growth_finite_degreeLE K (n + 1)
      have := Submodule.finiteDimensional_of_le (hb (n + 1) (by omega))
      have hmon := Submodule.finrank_mono (hw n hn)
      rcases (hb n hn).eq_or_lt with heq | hlt
      · obtain ⟨p, hp, hp0, _⟩ := hm n hn
        have hne : W n ≠ ⊥ := fun h => hp0 (by simpa [h] using hp)
        have hstep := finrank_lt_nextPiece (hb n hn) hne
        rw [heq] at hstep hmon
        rw [growth_finrank_degreeLE] at hstep
        omega
      · have hstep := finrank_add_two_le_nextPiece hlt (hm n hn) (hd n hn)
        have := ih (by omega)
        omega
  have := growth_finite_degreeLE K c
  have hc := hdim c hj le_rfl
  exact (Submodule.eq_of_le_of_finrank_le (hb c hj)
    (by rw [growth_finrank_degreeLE]; omega)).ge

end SpechtRankExponents
