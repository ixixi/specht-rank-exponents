module

public import SpechtRankExponents.JetSpan

/-! Dimension bound for the existence of annihilators. -/
@[expose] public section
noncomputable section
open Polynomial Module

namespace SpechtRankExponents

def catalecticant (D k : ℕ) (c : ℕ → ℂ) : Form k →ₗ[ℂ] Dual ℂ (Form (D-k)) :=
  LinearMap.mk₂ ℂ (fun f q => pairMap c (f.val * q.val))
    (by intros; rw [Submodule.coe_add,add_mul,map_add])
    (by intros; rw [Submodule.coe_smul,smul_mul_assoc,map_smul])
    (by intros; rw [Submodule.coe_add,mul_add,map_add])
    (by intros; rw [Submodule.coe_smul,mul_smul_comm,map_smul])

theorem exists_annihilator_of_half_lt {D k : ℕ} (c : ℕ → ℂ) (hk : k ≤ D)
    (h : D < 2*k) : ∃ g : ℂ[X], g ≠ 0 ∧ Annihilates D c k g := by
  have he (n : ℕ) : finrank ℂ (Form n) = n+1 := by
    rw [finrank_eq_card_basis (degreeLT.basis ℂ (n+1)),Fintype.card_fin]
  have hd : finrank ℂ (Dual ℂ (Form (D-k))) < finrank ℂ (Form k) := by
    rw [Subspace.dual_finrank_eq,he,he]
    omega
  obtain ⟨f,hf,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := catalecticant D k c) hd)
  refine ⟨f.val,fun hv => hn (Subtype.ext hv),hk,mem_form.mp f.property,?_⟩
  intro q hq
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp hf) (⟨q,mem_form.mpr hq⟩ : Form (D-k))


/-- The last occupied coordinate forces a strict width bound whenever
the first nonzero coefficient of the annihilator is visible. -/
theorem Annihilates.last_width {D k J : ℕ} {g : ℂ[X]} {c : ℕ → ℂ}
    (ha : Annihilates D c k g) (hg : g ≠ 0) (hJ : J ≤ D)
    (h : c J ≠ 0) (hzero : ∀ i, J < i → i ≤ D → c i = 0)
    (he : ordAt k g (some 0) ≤ J) :
    D - J < k - ordAt k g (some 0) := by
  let e := ordAt k g (some 0)
  have hprev : ∀ i < e, g.coeff i = 0 := by
    rw [← X_pow_dvd_iff]
    simpa using (le_rootMultiplicity_iff hg (a := 0) (n := e)).mp le_rfl
  have he' : g.coeff e ≠ 0 := by
    intro hz
    have hn := (rootMultiplicity_le_iff hg 0 e).mp le_rfl
    rw [map_zero,sub_zero,X_pow_dvd_iff] at hn
    exact hn (fun i hi => if h : i = e then h ▸ hz else hprev i (by omega))
  have hek : e ≤ k :=
    le_trans (le_of_not_gt (fun h => he' (coeff_eq_zero_of_natDegree_lt h))) ha.2.1
  change e ≤ J at he
  change D-J < k-e
  by_contra! hle
  have ht := (annihilates_iff ha.1 ha.2.1).mp ha (J-e) (by omega)
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_range.mpr (by omega))] at ht
  · rw [Nat.add_sub_of_le he] at ht
    exact (mul_ne_zero he' h) ht
  · intro i hi hne
    have hik := Finset.mem_range.mp hi
    rcases lt_or_gt_of_ne hne with hp | hp
    · rw [hprev _ hp,zero_mul]
    · rw [hzero _ (by omega) (by omega),mul_zero]


theorem annihilates_of_tail {D k J : ℕ} {g : ℂ[X]} {c : ℕ → ℂ}
    (hg : g ≠ 0) (hk : k ≤ D) (hgk : g.natDegree ≤ k)
    (hzero : ∀ i, J < i → i ≤ D → c i = 0)
    (he : J < ordAt k g (some 0)) : Annihilates D c k g := by
  have hprev : ∀ i < ordAt k g (some 0), g.coeff i = 0 := by
    rw [← X_pow_dvd_iff]
    simpa using (le_rootMultiplicity_iff hg (a := 0) (n := ordAt k g (some 0))).mp le_rfl
  apply (annihilates_iff hk hgk).mpr
  intro j hj
  apply Finset.sum_eq_zero
  intro i hi
  have hik := Finset.mem_range.mp hi
  by_cases h : i ≤ J
  · rw [hprev i (by omega),zero_mul]
  · rw [hzero _ (by omega) (by omega),mul_zero]

end SpechtRankExponents
