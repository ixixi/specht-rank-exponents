module

public import SpechtRankExponents.RationalFlagCost

/-! One matrix over the rationals suffices for every threshold. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Module Finset
namespace SpechtRankExponents.Net
open Block

/-- Coordinates in a rational basis are rational on the standard axes.
Conjugating the expansion fixes all basis vectors and its sum. -/
theorem rational_dual_rows {ι : Type*} [Fintype ι] (B : Basis ι ℂ (ι → ℂ))
    (hB : ∀ i j, ∃ q : ℚ, B i j = q) :
    ∃ A : ι → ι → ℚ, ∀ v i, B.repr v i = ∑ j, (A i j : ℂ) * v j := by
  classical
  let e := Pi.basisFun ℂ ι
  have hr (i j : ι) : ∃ q : ℚ, B.repr (e j) i = q := by
    apply rational_of_fixed
    intro σ
    let c : ι → ℂ := fun k => σ (B.repr (e j) k)
    have he : ∑ k, c k • B k = e j := by
      funext l
      have hc := congrArg σ (congrFun (B.sum_repr (e j)) l)
      have hb (k : ι) : σ (B k l) = B k l := by
        obtain ⟨q,hq⟩ := hB k l
        rw [hq,map_ratCast]
      have hs : σ (e j l) = e j l := by simp [e,Pi.basisFun_apply,Pi.single_apply,apply_ite σ]
      simpa only [c,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,hb,hs] using hc
    have h := (B.repr_sum_self c).symm
    rw [he] at h
    exact congrFun h i
  choose A hA using hr
  refine ⟨A,fun v i => ?_⟩
  have he := congrArg (B.coord i) (e.sum_repr v)
  rw [map_sum] at he
  rw [← Basis.coord_apply,← he]
  apply sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,Basis.coord_apply,hA,Pi.basisFun_repr,mul_comm]

variable {Ω : Type*} [Nonempty Ω] {Φ : Ω → Point} {α : ℝ} {D : ℕ}

theorem costSpace_rows (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D)
    (B : Basis (Fin (D+1)) ℂ (Fin (D+1) → ℂ)) (hB : ∀ i j, ∃ q : ℚ, B i j = q)
    (hf : ∀ v, v ≠ 0 → IsGreatest {z | ∃ i, B.repr v i ≠ 0 ∧ fullCost Φ α D (B i) = z}
      (fullCost Φ α D v)) :
    ∃ A : Fin (D+1) → Fin (D+1) → ℚ,
      (∀ v i, B.repr v i = ∑ j, (A i j : ℂ) * v j) ∧
      ∀ y v, v ∈ costSpace Φ ha ha' hD y ↔
        ∀ i, y < fullCost Φ α D (B i) → ∑ j, (A i j : ℂ) * v j = 0 := by
  obtain ⟨A,hA⟩ := rational_dual_rows B hB
  refine ⟨A,hA,fun y v => ?_⟩
  rw [mem_costSpace _ ha ha' hD]
  simp only [← hA]
  by_cases hv : v = 0
  · simp [hv]
  rw [or_iff_right hv]
  obtain ⟨⟨i,hi,he⟩,hub⟩ := hf v hv
  constructor
  · intro h k hk
    by_contra hn
    exact hk.not_ge ((hub ⟨k,hn,rfl⟩).trans h)
  intro h
  exact he.ge.trans (le_of_not_gt fun hlt => hi (h i hlt))

/-- For all thresholds use the same matrix of dual coordinates and
keep just the rows whose weights exceed the threshold. -/
theorem rational_cost_rows (hc : ConjugationClosed Φ) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hD : 0 < D) :
    ∃ (B : Basis (Fin (D+1)) ℂ (Fin (D+1) → ℂ)) (A : Fin (D+1) → Fin (D+1) → ℚ),
      (∀ i j, ∃ q : ℚ, B i j = q) ∧ Monotone (fun i => fullCost Φ α D (B i)) ∧
      fullCost Φ α D (B (Fin.last D)) = (⨆ x, envelope (Φ x) α none 1) ∧
      (∀ v, v ≠ 0 → IsGreatest {z | ∃ i, B.repr v i ≠ 0 ∧ fullCost Φ α D (B i) = z}
        (fullCost Φ α D v)) ∧
      (∀ v i, B.repr v i = ∑ j, (A i j : ℂ) * v j) ∧
      ∀ y v, v ∈ costSpace Φ ha ha' hD y ↔
        ∀ i, y < fullCost Φ α D (B i) → ∑ j, (A i j : ℂ) * v j = 0 := by
  obtain ⟨B,hB,hm,ht,hf⟩ := rational_weighted_basis hc ha ha' hD
  obtain ⟨A,hA⟩ := costSpace_rows ha ha' hD B hB hf
  exact ⟨B,A,hB,hm,ht,hf,hA⟩

theorem classical_cost_rows (hd : Duality classicalSpectrum)
    (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D) :
    ∃ (A : Fin (D+1) → Fin (D+1) → ℚ) (w : Fin (D+1) → ℝ),
      Monotone w ∧ w (Fin.last D) = (⨆ x, envelope (classicalSpectrum x) α none 1) ∧
      ∀ y v, v ∈ costSpace classicalSpectrum ha ha' hD y ↔
        ∀ i, y < w i → ∑ j, (A i j : ℂ) * v j = 0 := by
  have hn := hd.nonempty
  obtain ⟨B,A,_,hm,ht,_,_,hA⟩ := rational_cost_rows classicalSpectrum_closed ha ha' hD
  exact ⟨A,fun i => fullCost classicalSpectrum α D (B i),hm,ht,hA⟩

end SpechtRankExponents.Net
