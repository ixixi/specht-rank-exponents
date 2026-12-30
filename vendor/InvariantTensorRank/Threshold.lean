module

public import InvariantTensorRank.Cost

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Block

open MvPolynomial Word Tensor

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable {I : ι → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {m n h t L : ℕ} {δ z : ℝ}

theorem jet_growth (hδ : 1 < δ) (hz : 1 ≤ z) (ht : z ≤ δ ^ t) (hm : 0 < m)
    (hn : t*n ≤ m) : z ^ (m+n) < (z * δ ^ 2) ^ m := by
  rw [pow_add, mul_pow, ← pow_mul]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  exact (pow_le_pow_left₀ (by positivity) ht n).trans_lt
    (by rw [← pow_mul]; exact pow_lt_pow_right₀ hδ (by omega))

/-- The C in this estimate does not depend on how often the jet is used. -/
theorem jet_powers (hδ : 1 < δ) (hz : 1 ≤ z) (ht : z ≤ δ ^ t)
    {p : (Fin (m+n) → Sym (∀ i, I i) h) → K}
    (hp : Symmetric p) (hα : asymptoticRank (lift p) ≤ z ^ (m+n))
    (a : Sym (∀ i, I i) h →₀ ℕ) (ha : a.degree = n) (hm : 0 < m) (hn : t*n ≤ m) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℕ,
      Cost I (u*m) (C * (z * δ ^ 2) ^ (u*m)) ((taylor (form p)).coeff a ^ u) := by
  obtain ⟨w,rfl⟩ := exists_counts a ha
  have less := (asymptotic_fixWord p w).trans_lt (hα.trans_lt (jet_growth hδ hz ht hm hn))
  have one : 1 ≤ (z * δ ^ 2) ^ m :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hz (one_le_pow₀ hδ.le))
  obtain ⟨C,hC,hpow⟩ := geometric _ one less
  refine ⟨C,hC,fun u => ?_⟩
  rw [form_taylor hp w, smul_pow]
  apply Cost.scalar
  apply (Cost.copies_bound (fixWord p w) u).mono
  rw [Nat.mul_comm u, pow_mul]
  exact hpow u

theorem jet_common (hδ : 1 < δ) (hz : 1 ≤ z) (ht : z ≤ δ ^ t)
    {p : (Fin m → Sym (∀ i, I i) h) → K}
    (hp : Symmetric p) (hα : asymptoticRank (lift p) ≤ z ^ m)
    (a : Sym (∀ i, I i) h →₀ ℕ) (hm : 0 < m) (ht' : 0 < t)
    (ha : (t+1) * a.degree ≤ m) (hd : (m - a.degree) ∣ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℕ,
      Cost I (u*L) (C * (z * δ ^ 2) ^ (u*L))
        (((taylor (form p)).coeff a ^ (L / (m - a.degree))) ^ u) := by
  rw [Nat.add_mul, one_mul] at ha
  obtain ⟨r,he⟩ := Nat.exists_eq_add_of_le' (show a.degree ≤ m by omega)
  subst m
  have hr : 0 < r := by
    have h : a.degree ≤ t*a.degree := Nat.le_mul_of_pos_left _ ht'
    omega
  rw [Nat.add_sub_cancel] at hd ⊢
  obtain ⟨C,hC,hpow⟩ := jet_powers hδ hz ht hp hα a rfl hr (by omega)
  refine ⟨C,hC,fun u => ?_⟩
  rw [← pow_mul, mul_comm (L/r)]
  have he' := hpow (u * (L/r))
  rw [mul_assoc u, mul_comm (L/r), Nat.mul_div_cancel' hd] at he'
  exact he'

theorem grouped_cost {B : Type*} (S : Finset B)
    (g : B → MvPolynomial (Sym (∀ i, I i) h) K) (R : ℝ)
    (C : B → ℝ) (hg : ∀ b ∈ S, ∀ u : ℕ, Cost I (u*L) (C b * R ^ (u*L)) (g b ^ u))
    (k : ℕ) (f : Fin k → MvPolynomial (Sym (∀ i, I i) h) K) (hf : ∀ i, f i ∈ g '' (S : Set B)) :
    Cost I (k*L) ((∏ b ∈ S, C b) * R ^ (k*L)) (∏ i, f i) := by
  classical
  choose v hv he using hf
  have hv' : ∀ i ∈ Finset.univ, v i ∈ S := fun i _ => hv i
  let c (b : B) := (Finset.univ.filter (fun i => v i = b)).card
  have hsum : (∑ b ∈ S, c b * L) = k * L := by
    rw [← Finset.sum_mul]
    congr 1
    exact (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (f := v) (t := S) hv').symm.trans
      (by simp)
  have hprod : ∏ i, f i = ∏ b ∈ S, g b ^ c b := by
    rw [← Finset.prod_fiberwise_of_maps_to hv' f]
    refine Finset.prod_congr rfl fun b _ => ?_
    refine (Finset.prod_congr rfl (g := fun _ => g b) ?_).trans (Finset.prod_const _)
    intro i hi
    rw [← he i, (Finset.mem_filter.mp hi).2]
  have h := Cost.prod S (fun b => c b * L) (fun b => C b * R ^ (c b * L))
    (fun b => g b ^ c b) (fun b hb => hg b hb (c b))
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum, ← hprod] at h
  exact h

theorem grouped_products {B : Type*} (S : Finset B)
    (g : B → MvPolynomial (Sym (∀ i, I i) h) K) (R : ℝ)
    (hg : ∀ b ∈ S, ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℕ, Cost I (u*L) (C * R ^ (u*L)) (g b ^ u)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k r : ℕ, ∀ f ∈ products (g '' (S : Set B)) k r,
      Cost I (r + k*L) ((((Fintype.card (∀ i, I i) : ℝ)^h)^r) * (C * R ^ (k*L))) f := by
  classical
  choose! c hc hpow using hg
  refine ⟨∏ b ∈ S, c b, Finset.one_le_prod₀ hc, fun k r f hf => ?_⟩
  obtain ⟨a,d,g',ha,hg',rfl⟩ := hf
  exact (Cost.residual _ _ ha).mul (grouped_cost S g R c hpow k g' hg')

theorem growth_bound {V d C : ℝ} {k r e : ℕ} (hδ : 1 < δ) (hz : 1 ≤ z)
    (hC : 1 ≤ C) (hV : 0 ≤ V) (hV' : V ≤ δ ^ t) (hd : 0 ≤ d) (hd' : d ≤ δ)
    (hr : r + k = m) (ht : t*r ≤ m + e) :
    d ^ m * (V ^ r * (C * (z * δ ^ 2) ^ k)) ≤ (C * δ ^ e) * (z * δ ^ 4) ^ m := by
  have hv : V ^ r ≤ δ ^ (m + e) := calc
    _ ≤ (δ ^ t) ^ r := pow_le_pow_left₀ hV hV' _
    _ = δ ^ (t*r) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hδ.le ht
  have hp : 1 ≤ z * δ ^ 2 := one_le_mul_of_one_le_of_one_le hz (one_le_pow₀ hδ.le)
  calc
    _ ≤ δ ^ m * (δ ^ (m+e) * (C * (z * δ ^ 2) ^ m)) := by
      gcongr
      omega
    _ = _ := by rw [pow_add, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 m,
      mul_comm 4 m, pow_mul, pow_mul]; ring

theorem family_bound [CharZero K] {B : Type*} [Nonempty B] (s : B → ℕ)
    (p : ∀ i, (Fin (s i) → Sym (∀ i, I i) h) → K)
    (hs : ∀ i, 0 < s i) (hp : ∀ i, Symmetric (p i)) (hne : ∀ i, p i ≠ 0)
    (hα : ∀ i, asymptoticRank (lift (p i)) ≤ z ^ s i)
    (hδ : 1 < δ) (hz : 1 ≤ z) (ht : z ≤ δ ^ t) (ht' : 0 < t)
    (hV : (Fintype.card (∀ i, I i) : ℝ)^h ≤ δ ^ t)
    (hd : (Fintype.card (Sym (∀ i, I i) h) : ℝ) ≤ δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i : B, (rank (lift (p i)) : ℝ) ≤ C * (z * δ ^ 4) ^ s i := by
  let f := fun i => form (p i)
  obtain ⟨F,L,c,_,hL,hdvd,hprod⟩ := finite_products f s
    (fun i => form_ne_zero (hp i) (hne i)) (fun i => form_homogeneous (p i))
    hs ht' (show 1 < t+1 by omega)
  let S := jets f s F (t+1)
  let g := jetPower f s L
  have hjet : ∀ b ∈ S, ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℕ,
      Cost I (u*L) (C * (z * δ ^ 2) ^ (u*L)) (g b ^ u) := by
    rintro ⟨i,a⟩ hb
    have ha := (mem_jets.mp hb).2.2
    rw [← Finsupp.degree_eq_sum] at ha
    have hdiv : s i - ∑ j, a j ∣ L := hdvd _ hb
    rw [← Finsupp.degree_eq_sum] at hdiv
    have h' := jet_common hδ hz ht (hp i) (hα i) a (hs i) ht' ha hdiv
    rw [Finsupp.degree_eq_sum] at h'
    exact h'
  obtain ⟨C,hC,hcost⟩ := grouped_products S g _ hjet
  let e := t * L * (c+1)
  refine ⟨C * δ ^ e, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hδ.le), fun i => ?_⟩
  let k := (t - 1) * s i / (t * L) - c
  let r := s i - k * L
  obtain ⟨hk,hr,hspan⟩ := hprod i
  have he : r + k * L = s i := Nat.sub_add_cancel hk
  refine le_trans (rank_from_form (hp i) ?_ ?_)
    (growth_bound hδ hz hC (by positivity) hV (by positivity) hd he hr)
  · positivity
  · refine (Submodule.span_mono ?_) hspan
    intro q hq
    have h' := hcost k r q hq
    rw [he] at h'
    exact h'

end Block
end InvariantTensorRank
