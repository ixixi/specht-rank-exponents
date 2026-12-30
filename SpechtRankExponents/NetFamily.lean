module

public import SpechtRankExponents.NetCost

/-! A common neighborhood for an entire sublevel set of symmetric arrays,
obtained by applying the finite product theorem to a family of all degrees. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation InvariantTensorRank InvariantTensorRank.Tensor
open InvariantTensorRank.Word InvariantTensorRank.Block MvPolynomial Filter Topology
namespace SpechtRankExponents.Net

variable {Ω : Type*} [TopologicalSpace Ω]

/-- The only continuity required is pointwise continuity on fixed finite arrays. -/
def Pointwise (Φ : Ω → Point) : Prop :=
  ∀ {I : Type} [Fintype I] (X : Array I), Continuous fun x => value (Φ x) X

variable {Φ : Ω → Point} {x : Ω} {I : Type} [Fintype I] [DecidableEq I]
  {m n h t L : ℕ} {δ z : ℝ}

theorem jet_cost (hc : Pointwise Φ) (hδ : 1 < δ) (hz : 1 ≤ z) (ht : z ≤ δ ^ t)
    {p : (Fin (m+n) → Alphabet I h) → ℂ} (hp : Symmetric p)
    (hα : value (Φ x) (lift p) ≤ z ^ (m+n))
    (a : Alphabet I h →₀ ℕ) (ha : a.degree = n) (hm : 0 < m) (hn : t*n ≤ m) :
    ∀ᶠ y in 𝓝 x, Cost (Φ y) I m ((z * δ ^ 2) ^ m) ((taylor (form p)).coeff a) := by
  obtain ⟨w,rfl⟩ := exists_counts a ha
  have less := (value_fixWord (Φ x) p w).trans_lt
    (hα.trans_lt (jet_growth hδ hz ht hm hn))
  have he : ∀ᶠ y in 𝓝 x, value (Φ y) (lift (fixWord p w)) < (z * δ ^ 2) ^ m :=
    (hc (lift (fixWord p w))).continuousAt.eventually (gt_mem_nhds less)
  filter_upwards [he] with y hy
  rw [form_taylor hp w]
  exact Cost.scalar ⟨fixWord p w,hy.le,rfl⟩ _

theorem common_jet_cost (hc : Pointwise Φ) (hδ : 1 < δ) (hz : 1 ≤ z) (ht : z ≤ δ ^ t)
    {p : (Fin m → Alphabet I h) → ℂ} (hp : Symmetric p)
    (hα : value (Φ x) (lift p) ≤ z ^ m)
    (a : Alphabet I h →₀ ℕ) (hm : 0 < m) (ht' : 0 < t)
    (ha : (t+1) * a.degree ≤ m) (hd : (m - a.degree) ∣ L) :
    ∀ᶠ y in 𝓝 x, Cost (Φ y) I L ((z * δ ^ 2) ^ L)
      ((taylor (form p)).coeff a ^ (L / (m - a.degree))) := by
  rw [Nat.add_mul, one_mul] at ha
  obtain ⟨r,he⟩ := Nat.exists_eq_add_of_le' (show a.degree ≤ m by omega)
  subst m
  have hr : 0 < r := by
    have h : a.degree ≤ t*a.degree := Nat.le_mul_of_pos_left _ ht'
    omega
  rw [Nat.add_sub_cancel] at hd ⊢
  filter_upwards [jet_cost hc hδ hz ht hp hα a rfl hr (by omega)] with y hy
  have hpow := hy.pow (L / r)
  rw [← pow_mul, Nat.mul_div_cancel' hd, Nat.mul_comm (L / r), Nat.mul_div_cancel' hd] at hpow
  exact hpow

theorem product_cost {φ : Point} {R : ℝ} {k r : ℕ}
    {S : Set (MvPolynomial (Alphabet I h) ℂ)}
    (hs : ∀ g ∈ S, Cost φ I L (R ^ L) g)
    {f : MvPolynomial (Alphabet I h) ℂ} (hf : f ∈ products S k r) :
    Cost φ I (r + k * L) ((((Fintype.card (Fin 3 → I) : ℝ)^h)^r) * R ^ (k * L)) f := by
  obtain ⟨a,d,g,ha,hg,rfl⟩ := hf
  have hprod := Cost.prod (φ := φ) Finset.univ (fun _ => L) (fun _ => R ^ L) g
    (fun i _ => hs _ (hg i))
  rw [Finset.sum_const,Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    ← pow_mul,Nat.mul_comm L k] at hprod
  exact (Cost.residual φ _ _ ha).mul hprod

/-- There is only one neighborhood and one constant for the entire family.
The use of continuity is confined to the finite set of selected coefficients. -/
theorem family (hc : Pointwise Φ) {B : Type*} [Nonempty B] (s : B → ℕ)
    (p : ∀ i, (Fin (s i) → Alphabet I h) → ℂ)
    (hs : ∀ i, 0 < s i) (hp : ∀ i, Symmetric (p i)) (hne : ∀ i, p i ≠ 0)
    (hα : ∀ i, value (Φ x) (lift (p i)) ≤ z ^ s i)
    (hδ : 1 < δ) (hz : 1 ≤ z) (ht : z ≤ δ ^ t) (ht' : 0 < t)
    (hV : (Fintype.card (Fin 3 → I) : ℝ)^h ≤ δ ^ t)
    (hd : (Fintype.card (Alphabet I h) : ℝ) ≤ δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ i : B,
      value (Φ y) (lift (p i)) ≤ C * (z * δ ^ 4) ^ s i := by
  let f := fun i => form (p i)
  obtain ⟨F,L,c,_,_,hdvd,hprod⟩ := finite_products f s
    (fun i => form_ne_zero (hp i) (hne i)) (fun i => form_homogeneous (p i))
    hs ht' (show 1 < t+1 by omega)
  let S := jets f s F (t+1)
  let g := jetPower f s L
  have hjet : ∀ᶠ y in 𝓝 x, ∀ b ∈ S, Cost (Φ y) I L ((z * δ ^ 2) ^ L) (g b) := by
    apply (eventually_all_finset S).mpr
    rintro ⟨i,a⟩ hb
    have ha := (mem_jets.mp hb).2.2
    rw [← Finsupp.degree_eq_sum] at ha
    have hdiv : s i - ∑ j, a j ∣ L := hdvd _ hb
    rw [← Finsupp.degree_eq_sum] at hdiv
    have he := common_jet_cost hc hδ hz ht (hp i) (hα i) a (hs i) ht' ha hdiv
    rw [Finsupp.degree_eq_sum] at he
    exact he
  let e := t * L * (c+1)
  refine ⟨1 * δ ^ e,by simpa using one_le_pow₀ (n := e) hδ.le,?_⟩
  filter_upwards [hjet] with y hy
  intro i
  let k := (t - 1) * s i / (t * L) - c
  let r := s i - k * L
  obtain ⟨hk,hr,hspan⟩ := hprod i
  have he : r + k * L = s i := Nat.sub_add_cancel hk
  refine le_trans (value_from_form (hp i) ?_ ?_)
    (growth_bound hδ hz (le_refl 1) (by positivity) hV (by positivity) hd he hr)
  · positivity
  · refine (Submodule.span_mono ?_) hspan
    intro q hq
    have hp' := product_cost (φ := Φ y) (L := L) (R := z * δ ^ 2)
      (S := g '' (S : Set _)) (k := k) (r := r)
      (by rintro _ ⟨b,hb,rfl⟩; exact hy _ hb) hq
    rw [he] at hp'
    simp only [Set.mem_ofPred_eq, one_mul]
    exact hp'

end SpechtRankExponents.Net
