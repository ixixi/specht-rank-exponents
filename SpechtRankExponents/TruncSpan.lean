module

public import SpechtRankExponents.TruncPrefix

/-! The prefix of the flag as an actual subspace of harmonic forms. -/
@[expose] public section
noncomputable section
open Finset SpechtRankSeparation Module
open scoped Classical

namespace SpechtRankExponents
variable {N t J : ℕ} {c : ℕ → ℂ}

theorem form_truncate (N : ℕ) (hj : J ≤ t/2) (ht : ∀ i, J < i → i ≤ t/2 → c i = 0) :
    T N t (t/2) c = (∑ i ∈ range (J+1), c i • F N t i : CForm N t) := by
  funext x y z
  simp only [T,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hj))
  intro i hi hi'
  simp only [mem_range] at hi hi'
  rw [ht i (by omega) (by omega),zero_mul]

theorem form_nonzero_iff (hN : 3*t ≤ N) (c : ℕ → ℂ) :
    T N t (t/2) c ≠ 0 ↔ ∃ i ≤ t/2, c i ≠ 0 := by
  constructor
  · intro hn
    by_contra! hc
    apply hn
    funext x y z
    exact sum_eq_zero fun i hi => by
      rw [hc i (Nat.lt_succ_iff.mp (mem_range.mp hi)),zero_mul]
  rintro ⟨i,hi,hc⟩ h
  rw [← toSpecht_functional] at h
  have he := toSpecht_injective hN (h.trans (map_zero _).symm)
  exact hc ((functional_basis c (⟨i,by omega⟩ : Fin (t/2+1))).symm.trans
    (DFunLike.congr_fun he _))

theorem prefix_span (hN : 3*t ≤ N) (hj : J ≤ t/2) (w : CForm N t) :
    w ∈ initialSpan (F N t) J ∧ w ≠ 0 ↔
      ∃ c : ℕ → ℂ, (∃ i ≤ t/2, c i ≠ 0) ∧
        (∀ i, J < i → i ≤ t/2 → c i = 0) ∧ w = T N t (t/2) c := by
  constructor
  · rintro ⟨hw,hn⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
    let c := fun i : ℕ => if hi : i < J+1 then a ⟨i,hi⟩ else 0
    have ht (i : ℕ) (hi : J < i) (_ : i ≤ t/2) : c i = 0 := by
      simp only [c,dite_eq_right (show ¬i < J+1 by omega)]
    have he : w = T N t (t/2) c := by
      rw [form_truncate N hj ht,← ha]
      rw [← Fin.sum_univ_eq_sum_range (fun i => c i • F N t i) (J+1)]
      apply sum_congr rfl
      intro i _
      simp only [c,dite_eq_left i.isLt]
    exact ⟨c,(form_nonzero_iff hN c).mp (he ▸ hn),ht,he⟩
  rintro ⟨c,hc,ht,rfl⟩
  refine ⟨?_,(form_nonzero_iff hN c).mpr hc⟩
  rw [form_truncate N hj ht]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (mem_initialSpan (F N t) (Nat.lt_succ_iff.mp (mem_range.mp hi)))

theorem prefixValues_image (hN : 3*t ≤ N) (hj : J ≤ t/2) (L : CForm N t → ℝ) :
    prefixValues (fun c => L (T N t (t/2) c)) (t/2) J =
      L '' {w | w ∈ initialSpan (F N t) J ∧ w ≠ 0} := by
  ext x
  constructor
  · rintro ⟨c,hc,ht,rfl⟩
    exact ⟨_,(prefix_span hN hj _).mpr ⟨c,hc,ht,rfl⟩,rfl⟩
  rintro ⟨w,hw,rfl⟩
  obtain ⟨c,hc,ht,rfl⟩ := (prefix_span hN hj w).mp hw
  exact ⟨c,hc,ht,rfl⟩

theorem rising_form (N : ℕ) (hj : J ≤ t/2) (L u v : ℂ) :
    T N t (t/2) (risingSeq L u v J) =
      (∑ i ∈ range (J+1), (L^i * rising u i / rising v i) • F N t i : CForm N t) := by
  rw [form_truncate N hj (fun i hi _ => by simp [risingSeq, not_le.mpr hi])]
  exact sum_congr rfl fun i hi => by simp [risingSeq,Nat.lt_succ_iff.mp (mem_range.mp hi)]

end SpechtRankExponents
