module

public import InvariantTensorRank.JetIdeal

@[expose] public section

/-! Extract the homogeneous component of an ideal-power expression. -/

noncomputable section
namespace InvariantTensorRank

open MvPolynomial
open scoped Pointwise

variable {σ K ι : Type*} [Field K]

/-- Products of exactly `k` elements from `S` and a residual monomial of
the prescribed degree. -/
def products (S : Set (MvPolynomial σ K)) (k u : ℕ) :=
  {z | ∃ (a : σ →₀ ℕ) (r : K) (g : Fin k → MvPolynomial σ K),
    a.degree = u ∧ (∀ i, g i ∈ S) ∧ monomial a r * (∏ i, g i) = z}

theorem homogeneous_products {S : Set (MvPolynomial σ K)} {L k m : ℕ}
    (hs : ∀ g ∈ S, g.IsHomogeneous L) {p : MvPolynomial σ K} (hp : p.IsHomogeneous m)
    (hi : p ∈ (Ideal.span S) ^ k) :
    p ∈ Submodule.span K (products S k (m - k * L)) := by
  classical
  let T := Submodule.span K (products S k (m - k * L))
  change p ∈ (Submodule.span (MvPolynomial σ K) S) ^ k at hi
  rw [Submodule.span_pow] at hi
  suffices h : ∀ b : MvPolynomial σ K, homogeneousComponent m (b * p) ∈ T by
    simpa [homogeneousComponent_eq_self hp] using h 1
  clear hp
  induction hi using Submodule.span_induction with
  | mem p hp' =>
    obtain ⟨g, hg, rfl⟩ := Set.mem_pow_iff_prod.mp hp'
    intro b
    have prod : (∏ i, g i).IsHomogeneous (k * L) := by
      simpa using IsHomogeneous.prod Finset.univ g (fun _ => L) (fun i _ => hs _ (hg i))
    rw [b.as_sum, Finset.sum_mul, map_sum]
    apply T.sum_mem
    intro a _
    have hh := (isHomogeneous_monomial (b.coeff a) (rfl : a.degree = a.degree)).mul prod
    rw [homogeneousComponent_of_mem hh]
    split_ifs with he
    · exact Submodule.subset_span ⟨a, b.coeff a, g, by omega, hg, rfl⟩
    · exact T.zero_mem
  | zero => intro b; simp
  | add x y _ _ hx hy =>
    intro b
    rw [mul_add, map_add]
    exact T.add_mem (hx _) (hy _)
  | smul a x _ hx =>
    intro b
    rw [smul_eq_mul, ← mul_assoc]
    exact hx _


/-- The residual monomial costs at most a fraction `1/t` of the degree plus
a constant. Both inequalities include the case of an empty product. -/
theorem residual_bound {t L : ℕ} (ht : 0 < t) (hL : 0 < L) (c m : ℕ) :
    let k := (t - 1) * m / (t * L) - c
    k * L ≤ m ∧ t * (m - k * L) ≤ m + t * L * (c + 1) := by
  let n := (t - 1) * m / (t * L)
  let k := n - c
  have hlt : (t - 1) * m < t * L * (n + 1) :=
    Nat.lt_mul_div_succ _ (Nat.mul_pos ht hL)
  have hle : t * L * n ≤ (t - 1) * m := Nat.mul_div_le .. 
  have hk : k * L ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ ht
    rw [mul_comm k, ← mul_assoc]
    exact ((Nat.mul_le_mul_left (t * L) (Nat.sub_le n c)).trans hle).trans
      (Nat.mul_le_mul_right m (Nat.sub_le _ _))
  refine ⟨hk, ?_⟩
  change t * (m - k * L) ≤ _
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
  have he : t * m = (t - 1) * m + m := by
    rw [← Nat.succ_mul, show (t - 1).succ = t by omega]
  have hnc : n + 1 ≤ k + (c + 1) := by omega
  have h := hlt.le.trans (Nat.mul_le_mul_left (t * L) hnc)
  rw [he]
  rw [mul_add (t * L) k, mul_assoc t L k, mul_comm L k] at h
  omega

/-- A fixed finite list of low Taylor coefficients suffices in every degree.
Every term uses exactly `k` common-degree powers and a residual monomial
of degree `m-kL`. -/
theorem finite_products [Fintype σ] [CharZero K] [Nonempty ι]
    (f : ι → MvPolynomial σ K) (s : ι → ℕ)
    (hf : ∀ i, f i ≠ 0) (hs : ∀ i, (f i).IsHomogeneous (s i))
    (hpos : ∀ i, 0 < s i) {t A : ℕ} (ht : 0 < t) (hA : 1 < A) :
    ∃ (F : Finset ι) (L c : ℕ), F.Nonempty ∧ 0 < L ∧
      (∀ z ∈ jets f s F A, jetSize s z ∣ L) ∧
      ∀ j, let m := s j
           let k := (t - 1) * m / (t * L) - c
           k * L ≤ m ∧ t * (m - k * L) ≤ m + t * L * (c + 1) ∧
           f j ∈ Submodule.span K
             (products (jetPower f s L '' (jets f s F A : Set _)) k (m - k * L)) := by
  obtain ⟨F,L,c,hF,hL,hd,hI⟩ := finite_ideal f s hf (fun i => (hs i).totalDegree_le) hpos ht hA
  refine ⟨F,L,c,hF,hL,hd,fun j => ?_⟩
  have h := residual_bound ht hL c (s j)
  refine ⟨h.1,h.2,homogeneous_products (L := L) ?_ (hs j) (hI j)⟩
  rintro _ ⟨⟨i,a⟩,hz,rfl⟩
  have ha := homogeneous_taylor (hs i) a
  rw [Finsupp.degree_eq_sum] at ha
  have he := ha.pow (L / jetSize s (i,a))
  change _ ∈ homogeneousSubmodule σ K _ at he
  have eq : (s i - ∑ x, a x) * (L / jetSize s (i,a)) = L := Nat.mul_div_cancel' (hd _ hz)
  rw [eq] at he
  exact he

end InvariantTensorRank
