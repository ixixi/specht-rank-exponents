module

public import InvariantTensorRank.Simplex
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace InvariantTensorRank
open Module MvPolynomial
open scoped Classical
universe w

variable {K σ ι : Type*} [Field K] [Fintype σ] [Nonempty ι]

/-- The same selection works for all bounded valuations and all radii. -/
def detects (f : ι → MvPolynomial σ K) (s : ι → ℕ) (t A : ℕ) (F : Finset ι) :=
  ∀ (Γ : Type w) [LinearOrderedCommGroupWithZero Γ] (V : Test σ K Γ) (r : Γ), 0 < r → r ≤ 1 →
    (∀ i ∈ F, V.controls r t A (f i) (s i)) →
      ∀ j, V.v (f j) ≤ r ^ ((t - 1) * s j)

/-- At most the dimension ratio many failures are possible. -/
theorem window_selection
    (f : ι → MvPolynomial σ K) (s : ι → ℕ)
    (hf : ∀ i, f i ≠ 0) (hpos : ∀ i, 0 < s i) {t A : ℕ} (ht : 0 < t) (hA : 0 < A)
    (o : Option σ)
    (hle : ∀ D (p : MvPolynomial σ K), p ∈ restrictSupport K (simplex o D) →
      p.totalDegree ≤ D)
    (hmul : ∀ i D, s i ∣ D → ∀ p ∈ restrictSupport K (simplex o D),
      f i ^ (t*A*D / s i) * p ∈ restrictSupport K (simplex o ((t*A+1)*D))) :
    ∃ F : Finset ι, F.Nonempty ∧ F.card ≤ (t*A+1)^Fintype.card {i // o ≠ some i} ∧
       detects.{w} f s t A F := by
  let q := t*A
  let B := (q+1)^Fintype.card {i // o ≠ some i}
  let W (D : ℕ) := restrictSupport K (simplex o D)
  have hw (D : ℕ) : finrank K (W D) = Fintype.card (simplex o D) :=
    finrank_eq_card_basis (basisRestrictSupport K _)
  have hwf (D : ℕ) : Module.Finite K (W D) :=
    Module.Finite.of_basis (basisRestrictSupport K (simplex o D))
  let U (D : ℕ) (i : ι) := (W D).map (LinearMap.mulLeft K (f i ^ (q*D/s i)))
  let L (D : ℕ) (F : Finset ι) := ⨆ i ∈ F, U D i
  have ule (D : ℕ) (i : ι) (hi : s i ∣ D) : U D i ≤ W ((q+1)*D) := by
    rintro _ ⟨p,hp,rfl⟩
    exact hmul i D hi p hp
  have lle (D : ℕ) (F : Finset ι) (hF : ∀ i ∈ F, s i ∣ D) : L D F ≤ W ((q+1)*D) :=
    iSup_le fun i => iSup_le fun hi => ule D i (hF i hi)
  suffices ∃ F : Finset ι, F.card ≤ B ∧ detects.{w} f s t A F by
    obtain ⟨F,hc,h⟩ := this
    by_cases hF : F.Nonempty
    · exact ⟨F,hF,hc,h⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hF] at h
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨{i}, Finset.singleton_nonempty _, ?_, fun Γ inst V r hr hr1 _ => h Γ V r hr hr1 (by simp)⟩
    rw [Finset.card_singleton]
    exact Nat.pow_pos (Nat.succ_pos _)

  by_contra! h
  have many (n : ℕ) (hn : n ≤ B+1) : ∃ (F : Finset ι) (m : ℕ), F.card ≤ n ∧ 0 < m ∧
      ∀ D, 0 < D → m ∣ D → (∀ i ∈ F, s i ∣ D) ∧ n * finrank K (W D) ≤ finrank K (L D F) := by
    induction n with
    | zero => exact ⟨∅,1,by simp⟩
    | succ n ih =>
      obtain ⟨F,m,hc,hm,hF⟩ := ih (by omega)
      have hbad := h F (hc.trans (Nat.le_of_succ_le_succ hn))
      unfold detects at hbad
      push Not at hbad
      obtain ⟨Γ,inst,V,r,hr,hr1,hold,j,hnew⟩ := hbad
      refine ⟨insert j F,m*s j,(Finset.card_insert_le ..).trans (Nat.succ_le_succ hc),
        Nat.mul_pos hm (hpos j),?_⟩
      intro D hD hd
      obtain ⟨hi,old⟩ := hF D hD (dvd_trans (dvd_mul_right ..) hd)
      have hj : s j ∣ D := dvd_trans (dvd_mul_left ..) hd
      refine ⟨by simp only [Finset.forall_mem_insert]; exact ⟨hj,hi⟩,?_⟩
      have hc : 0 < r^q := pow_pos hr _
      have hc1 : r^q ≤ 1 := pow_le_one₀ hr.le hr1
      have hsmall : L D F ≤ V.wideBall hc hc1 (r^(t*(q*D))) := by
        apply iSup_le
        intro i
        apply iSup_le
        intro hmem
        rintro _ ⟨p,_,rfl⟩
        change V.wide _ hc ((f i) ^ (q*D/s i) * p) ≤ _
        rw [map_mul,map_pow]
        refine (mul_le_of_le_one_right zero_le (V.wide_le hc hc1 _)).trans ?_
        refine (pow_le_pow_left₀ zero_le (V.wide_upper hr hr1 hA (hold i hmem)) _).trans ?_
        rw [← pow_mul,mul_assoc,Nat.mul_div_cancel' (dvd_mul_of_dvd_right (hi i hmem) q)]
      have sep : Disjoint (L D F) (U D j) := by
        apply Submodule.disjoint_def.mpr
        rintro _ hx ⟨p,hp,rfl⟩
        by_cases hp0 : p = 0
        · simp [hp0]
        have hmul : s j * (q*D/s j) = q*D := Nat.mul_div_cancel' (dvd_mul_of_dvd_right hj q)
        have hpow : q*D/s j ≠ 0 := by
          intro hz
          rw [hz,mul_zero] at hmul
          exact (Nat.mul_pos (Nat.mul_pos ht hA) hD).ne hmul
        have hlt := pow_lt_pow_left₀ (hnew.trans_le (V.le_wide hc _))
          (pow_nonneg hr.le _) hpow
        have hlow := V.top_bound hc hc1 (hle D p hp) hp0
        have strict := (mul_lt_mul_of_pos_right hlt (pow_pos hc _)
          |>.trans_le (mul_le_mul_of_nonneg_left hlow zero_le))
        rw [← pow_mul,← pow_mul,← pow_add,mul_assoc (t-1),hmul,← Nat.succ_mul,
            show (t-1).succ = t by omega,← map_pow,← map_mul] at strict
        exact (strict.not_ge (hsmall hx)).elim
      have := Submodule.finiteDimensional_of_le (lle D F hi)
      have := Submodule.finiteDimensional_of_le (ule D j hj)
      have rank := Submodule.finrank_sup_add_finrank_inf_eq (L D F) (U D j)
      have inj : Function.Injective (LinearMap.mulLeft K (f j ^ (q*D/s j))) :=
        fun _ _ e => mul_left_cancel₀ (pow_ne_zero _ (hf j)) e
      have dim : finrank K (U D j) = finrank K (W D) :=
        (Submodule.equivMapOfInjective _ inj (W D)).finrank_eq.symm
      rw [sep.eq_bot,finrank_bot,add_zero,dim] at rank
      have ins : L D (insert j F) = L D F ⊔ U D j := by
        simp only [L,Finset.mem_insert,iSup_or,iSup_iSup_eq_left,iSup_sup_eq]
        exact sup_comm _ _
      rw [ins,rank,Nat.succ_mul]
      exact Nat.add_le_add_right old _
  obtain ⟨F,D,_,hD,hF⟩ := many (B+1) le_rfl
  obtain ⟨hi,lower⟩ := hF D hD dvd_rfl
  have count := lower.trans (Submodule.finrank_mono (lle D F hi))
  rw [hw,hw] at count
  exact Nat.not_succ_le_self B (Nat.le_of_mul_le_mul_right (count.trans (simplex_bound o D q))
    (simplex_pos o D))

theorem finite_tests
    (f : ι → MvPolynomial σ K) (s : ι → ℕ)
    (hf : ∀ i, f i ≠ 0) (hs : ∀ i, (f i).totalDegree ≤ s i)
    (hpos : ∀ i, 0 < s i) {t A : ℕ} (ht : 0 < t) (hA : 0 < A) :
    ∃ F : Finset ι, F.Nonempty ∧ F.card ≤ (t*A+1)^Fintype.card σ ∧ detects.{w} f s t A F := by
  have eq (D : ℕ) : restrictSupport K (simplex (none : Option σ) D) = restrictTotalDegree σ K D := by
    simp [simplex,restrictTotalDegree]
    rfl
  have hc : Fintype.card {i : σ // (none : Option σ) ≠ some i} = Fintype.card σ := by simp
  rw [← hc]
  apply window_selection f s hf hpos ht hA none
  · intro D p hp
    rwa [eq,mem_restrictTotalDegree] at hp
  · intro i D _ p hp
    rw [eq,mem_restrictTotalDegree] at hp ⊢
    rw [add_mul,one_mul]
    apply (totalDegree_mul ..).trans
    exact Nat.add_le_add ((totalDegree_pow ..).trans
      ((Nat.mul_le_mul_left _ (hs i)).trans (Nat.div_mul_le_self _ _))) hp

theorem homogeneous_tests [Nonempty σ]
    (f : ι → MvPolynomial σ K) (s : ι → ℕ)
    (hf : ∀ i, f i ≠ 0) (hs : ∀ i, (f i).IsHomogeneous (s i))
    (hpos : ∀ i, 0 < s i) {t A : ℕ} (ht : 0 < t) (hA : 0 < A) :
    ∃ F : Finset ι, F.Nonempty ∧ F.card ≤ (t*A+1)^(Fintype.card σ-1) ∧ detects.{w} f s t A F := by
  obtain ⟨x⟩ := ‹Nonempty σ›
  have eq (D : ℕ) : restrictSupport K (simplex (some x) D) = homogeneousSubmodule σ K D := by
    rw [homogeneousSubmodule_eq_finsupp_supported]
    have h : simplex (some x) D = {d : σ →₀ ℕ | d.degree = D} := by
      ext a
      exact ⟨fun ha => ha.2 x rfl,fun ha => ⟨le_of_eq ha,fun _ _ => ha⟩⟩
    rw [h]
    rfl
  have hc : Fintype.card {i : σ // some x ≠ some i} = Fintype.card σ-1 := by
    rw [Fintype.card_subtype_compl (fun i => some x = some i)]
    simp
  rw [← hc]
  apply window_selection f s hf hpos ht hA (some x)
  · intro D p hp
    rw [eq,mem_homogeneousSubmodule] at hp
    exact hp.totalDegree_le
  · intro i D hi p hp
    rw [eq,mem_homogeneousSubmodule] at hp ⊢
    rw [add_mul,one_mul]
    have h := ((hs i).pow (t*A*D/s i)).mul hp
    rwa [Nat.mul_div_cancel' (dvd_mul_of_dvd_right hi (t*A))] at h

end InvariantTensorRank
