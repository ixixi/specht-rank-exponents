module

public import InvariantTensorRank.Normalization
public import InvariantTensorRank.Sharp
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! The finite family of Taylor tests gives a single ideal and a uniform loss. -/

noncomputable section
namespace InvariantTensorRank
open MvPolynomial

universe u v
variable {K : Type u} {σ : Type v} {ι Γ : Type*} [Field K]
variable [LinearOrderedCommGroupWithZero Γ]

/-- Integer powers of bounded valuations avoid extracting roots in the value group. -/
def rise (v : Valuation (MvPolynomial σ K) Γ) (hv : ∀ p, v p ≤ 1)
    {m : ℕ} (hm : 0 < m) : Test σ K Γ where
  v :=
    { toFun := fun p => v p ^ m
      map_zero' := by rw [map_zero, zero_pow hm.ne']
      map_one' := by rw [map_one, one_pow]
      map_mul' := by intros; rw [map_mul, mul_pow]
      map_add_le_max' := by
        intro p q
        rcases v.map_add' p q with h | h
        · exact le_max_of_le_left (pow_le_pow_left' h _)
        · exact le_max_of_le_right (pow_le_pow_left' h _) }
  bounded p := pow_le_one₀ zero_le (hv p)

theorem taylor_zero (g : MvPolynomial σ K) : (taylor g).coeff 0 = g := by
  have h : constantCoeff.comp (taylor (σ := σ) (K := K)) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [taylor]
  rw [← constantCoeff_eq]
  exact DFunLike.congr_fun h g

variable [Fintype σ]

/-- Keep exactly the nonzero low-order Taylor coefficients. -/
def jets (f : ι → MvPolynomial σ K) (s : ι → ℕ) (F : Finset ι) (A : ℕ) :
    Finset (ι × (σ →₀ ℕ)) := by
  classical
  exact F.biUnion fun i => ((taylor (f i)).support.filter
    (fun a => A * ∑ k, a k ≤ s i)).image (Prod.mk i)

theorem mem_jets {f : ι → MvPolynomial σ K} {s : ι → ℕ} {F : Finset ι} {A : ℕ}
    {i : ι} {a : σ →₀ ℕ} :
    (i,a) ∈ jets f s F A ↔ i ∈ F ∧ (taylor (f i)).coeff a ≠ 0 ∧ A * ∑ k, a k ≤ s i := by
  classical
  simp [jets, mem_support_iff]

def jetSize (s : ι → ℕ) (z : ι × (σ →₀ ℕ)) := s z.1 - ∑ k, z.2 k

def jetPower (f : ι → MvPolynomial σ K) (s : ι → ℕ) (L : ℕ) (z : ι × (σ →₀ ℕ)) :=
  (taylor (f z.1)).coeff z.2 ^ (L / jetSize s z)

def jetIdeal (f : ι → MvPolynomial σ K) (s : ι → ℕ) (F : Finset ι) (A L : ℕ) :=
  Ideal.span (jetPower f s L '' (jets f s F A : Set (ι × (σ →₀ ℕ))))

variable {f : ι → MvPolynomial σ K} {s : ι → ℕ} {F : Finset ι} {A L t : ℕ}

theorem jetPower_mem {z : ι × (σ →₀ ℕ)} (hz : z ∈ jets f s F A) :
    jetPower f s L z ∈ jetIdeal f s F A L := Ideal.subset_span ⟨z,hz,rfl⟩

theorem jetIdeal_ne_bot (hf : ∀ i, f i ≠ 0) (hF : F.Nonempty) :
    jetIdeal f s F A L ≠ ⊥ := by
  obtain ⟨i, hi⟩ := hF
  have hz : (i,0) ∈ jets f s F A := mem_jets.mpr ⟨hi, by simpa [taylor_zero] using hf i, by simp⟩
  have hm := jetPower_mem (L := L) hz
  intro heq
  rw [heq, Ideal.mem_bot] at hm
  exact pow_ne_zero _ (mem_jets.mp hz).2.1 hm

theorem jetSize_pos (hs : ∀ i, 0 < s i) (hA : 1 < A) {z : ι × (σ →₀ ℕ)}
    (hz : z ∈ jets f s F A) : 0 < jetSize s z := by
  obtain ⟨i,a⟩ := z
  have ha := (mem_jets.mp hz).2.2
  have hi := hs i
  have h := (Nat.mul_le_mul_right (∑ k, a k) hA).trans ha
  change 0 < s i - ∑ k, a k
  omega

omit [Fintype σ] in
theorem rise_apply (v : Valuation (MvPolynomial σ K) Γ) (hv : ∀ p, v p ≤ 1)
    {m : ℕ} (hm : 0 < m) (p : MvPolynomial σ K) :
    (rise v hv hm).v p = v p ^ m := rfl

theorem size_bound {x r : Γ} {m L t : ℕ} (hm : m ∣ L) (h : x ^ (L/m) ≤ r) :
    x ^ (t * L) ≤ r ^ (t * m) := by
  have he : (L / m) * (t * m) = t * L := by rw [mul_left_comm, Nat.div_mul_cancel hm]
  rw [← he, pow_mul]
  exact pow_le_pow_left' h _

/-- A single ideal bound controls all the low Taylor orders of all the
selected forms at once. -/
theorem jet_control (v : Valuation (MvPolynomial σ K) Γ) (hv : ∀ p, v p ≤ 1)
    (ht : 0 < t) (hL : 0 < L) (hd : ∀ z ∈ jets f s F A, jetSize s z ∣ L)
    {r : Γ} (hr : ∀ y ∈ jetIdeal f s F A L, v y ≤ r) {i : ι} (hi : i ∈ F) :
    (rise v hv (Nat.mul_pos ht hL)).controls r t A (f i) (s i) := by
  intro a ha
  rw [rise_apply]
  by_cases hp : (taylor (f i)).coeff a = 0
  · rw [hp, map_zero, zero_pow (Nat.mul_pos ht hL).ne']; exact zero_le
  have hz : (i,a) ∈ jets f s F A := mem_jets.mpr ⟨hi, hp, ha⟩
  have hb := hr (jetPower f s L (i,a)) (jetPower_mem (L := L) hz)
  unfold jetPower at hb
  rw [map_pow] at hb
  exact size_bound (t := t) (hd _ hz) hb

/-- The finite approximation supplies a uniform ideal-power containment.
The integer `c` and the list of generators are chosen before the target index. -/
theorem finite_ideal [CharZero K] [Nonempty ι]
    (f : ι → MvPolynomial σ K) (s : ι → ℕ)
    (hf : ∀ i, f i ≠ 0) (hs : ∀ i, (f i).totalDegree ≤ s i)
    (hpos : ∀ i, 0 < s i) (ht : 0 < t) (hA : 1 < A) :
    ∃ (F : Finset ι) (L c : ℕ), F.Nonempty ∧ 0 < L ∧
      (∀ z ∈ jets f s F A, jetSize s z ∣ L) ∧
      ∀ j, f j ∈ jetIdeal f s F A L ^ (((t - 1) * s j / (t * L)) - c) := by
  classical
  obtain ⟨F, hF, _, htest⟩ := finite_tests.{max u v} (A := A) f s hf hs hpos ht (by
    exact Nat.zero_lt_of_lt hA)
  let L := ∏ z ∈ jets f s F A, jetSize s z
  have hL : 0 < L := Finset.prod_pos fun _ hz => jetSize_pos hpos hA hz
  have hd (z) (hz : z ∈ jets f s F A) : jetSize s z ∣ L := Finset.dvd_prod_of_mem _ hz
  let I := jetIdeal f s F A L
  obtain ⟨c,hc⟩ := uniform_loss I (rees_normalization I (jetIdeal_ne_bot hf hF))
  refine ⟨F,L,c,hF,hL,hd,fun j => hc _ _ ?_⟩
  apply rees_integral
  intro Γ inst v hv r hr hr1 hI
  have htL := Nat.mul_pos ht hL
  have bound := htest Γ (rise v hv htL) r hr hr1
    (fun _ hi => jet_control v hv ht hL hd hI hi) j
  rw [rise_apply] at bound
  apply (pow_le_pow_iff_left₀ zero_le zero_le htL.ne').mp
  rw [← pow_mul]
  exact bound.trans (pow_le_pow_of_le_one hr.le hr1 (Nat.div_mul_le_self _ _))

end InvariantTensorRank
