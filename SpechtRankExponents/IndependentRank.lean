module

public import SpechtRankExponents.IndependentPowers
public import SpechtRankExponents.RationalFlagDescent

/-! A finite comparison of ordinary ranks via the orbit of the coefficient vector. -/
@[expose] public section
noncomputable section
open Finset SpechtRankSeparation InvariantTensorRank.Tensor
open scoped Classical

namespace SpechtRankExponents.Net
open Binary

variable {D : ℕ} {c : ℕ → ℂ} {ι : Type*} [Fintype ι]

theorem orbit_axes [DecidableEq ι] (v : ι → ℂ) (hv : LinearIndependent ℚ v) (i : ι) :
    (fun j => if j = i then (1:ℂ) else 0) ∈
      Submodule.span ℂ (Set.range fun σ : ℂ ≃+* ℂ => σ ∘ v) := by
  let U := Submodule.span ℂ (Set.range fun σ : ℂ ≃+* ℂ => σ ∘ v)
  have hs (σ : ℂ ≃+* ℂ) (w : ι → ℂ) (hw : w ∈ U) : σ ∘ w ∈ U := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨τ,rfl⟩ := hw
      exact Submodule.subset_span ⟨τ.trans σ,rfl⟩
    | zero =>
      convert U.zero_mem using 1
      funext j
      exact map_zero σ
    | add u w _ _ hu hw =>
      convert U.add_mem hu hw using 1
      funext j
      exact map_add σ _ _
    | smul a u _ hu =>
      convert U.smul_mem (σ a) hu using 1
      funext j
      exact map_mul σ _ _
  have hmem : v ∈ U := Submodule.subset_span ⟨RingEquiv.refl ℂ,rfl⟩
  obtain ⟨g,hg⟩ := hv.repr.exists_extend
  convert rational_coordinate_map (rational_span U hs) hmem ((Finsupp.lapply i).comp g) using 1
  funext j
  let x : ↥(Submodule.span ℚ (Set.range v)) := ⟨v j,Submodule.subset_span ⟨j,rfl⟩⟩
  have he : g (v j) = Finsupp.single j 1 :=
    (LinearMap.congr_fun hg x).trans (hv.repr_eq_single j x rfl)
  simp [he,Finsupp.single_apply]
  split <;> simp_all

def supportArray (N t D : ℕ) (c : ℕ → ℂ) :
    (↥(coeffSupport D c) → ℂ) →ₗ[ℂ] Array (Fin (Module.finrank ℂ (Harmonic N t))) where
  toFun v := ∑ j : ↥(coeffSupport D c), v j • harmonicArray N t D (central j)
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,smul_smul]

theorem supportArray_orbit (N t D : ℕ) (c : ℕ → ℂ) (σ : ℂ ≃+* ℂ) :
    supportArray N t D c (fun j => σ (c j)) = harmonicArray N t D (σ ∘ c) := by
  change (∑ j : ↥(coeffSupport D c), σ (c j) • harmonicArray N t D (central j)) = _
  rw [← Finset.attach_eq_univ, Finset.sum_attach _ (fun j => σ (c j) • harmonicArray N t D (central j))]
  funext x
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,harmonicArray,T,Function.comp_apply]
  rw [← sum_subset (filter_subset (fun j => c j ≠ 0) (range (D+1))) (by
    intro j hj hj'
    have hz : c j = 0 := by simpa [hj] using hj'
    simp [hz])]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mpr (Nat.lt_succ_of_le (mem_coeffSupport.mp hi).1)
  simp [central,h]

theorem independent_finite_ranks (N t D : ℕ) (c : ℕ → ℂ) (hc : independentEntries D c) :
    let w := (coeffSupport D c).card
    let M := (coeffSupport D c).sup (fun i => rank (harmonicArray N t D (central i)))
    let R := rank (harmonicArray N t D c)
    M ≤ w * R ∧ R ≤ w * M := by
  intro w M R
  let S := ↥(coeffSupport D c)
  let v : S → ℂ := fun i => c i
  let L := supportArray N t D c
  constructor
  · refine Finset.sup_le fun i hi => ?_
    let k : S := ⟨i,hi⟩
    have hq : ∀ q ∈ Set.range (fun σ : ℂ ≃+* ℂ => σ ∘ v), (rank (L q) : ℝ) ≤ R := by
      rintro _ ⟨σ,rfl⟩
      change (rank (supportArray N t D c (fun j => σ (c j))) : ℝ) ≤ R
      rw [supportArray_orbit,rank_harmonic_conjugate]
    have h := rank_span (I := legs _) L (orbit_axes v hc k) (Nat.cast_nonneg R) hq
    have he : L (fun j => if j = k then (1:ℂ) else 0) = harmonicArray N t D (central i) := by
      change (∑ j : S, (if j = k then (1:ℂ) else 0) • harmonicArray N t D (central j)) = _
      rw [sum_eq_single_of_mem k (mem_univ k)]
      · simp [k]
      intro j _ hj
      simp [hj]
    rw [he] at h
    have hw : Fintype.card S = w := Fintype.card_coe _
    change Fintype.card ↥(coeffSupport D c) = w at hw
    rw [hw] at h
    exact_mod_cast h
  have he : harmonicArray N t D c = ∑ j : S, c j • harmonicArray N t D (central j) :=
    (supportArray_orbit N t D c (RingEquiv.refl ℂ)).symm
  unfold R
  rw [he]
  refine (rank_sum _ _).trans ?_
  have hcard : (univ : Finset S).card = w := by rw [card_univ]; exact Fintype.card_coe _
  rw [← hcard,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun j _ => (rank_smul _ _).trans
    (le_sup (f := fun i => rank (harmonicArray N t D (central i))) j.property)

end SpechtRankExponents.Net
