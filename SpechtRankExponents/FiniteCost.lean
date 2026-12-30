module

public import SpechtRankExponents.Variational
public import SpechtRankExponents.CommonRank

/-! The finite coefficient space and its weak sublevels, with zero adjoined. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Polynomial Finset
namespace SpechtRankExponents.Net
open Block

variable {Ω : Type*} {α y : ℝ} {D : ℕ}

/-- Extension by zero outside the coefficient window. -/
def pad (v : Fin (D+1) → ℂ) (i : ℕ) : ℂ := if h : i < D+1 then v ⟨i,h⟩ else 0

@[simp] theorem pad_fin (v : Fin (D+1) → ℂ) (i : Fin (D+1)) : pad v i = v i :=
  dite_eq_left i.isLt

theorem pad_ne {v : Fin (D+1) → ℂ} (h : v ≠ 0) : ∃ i ≤ D, pad v i ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact ⟨i,Nat.le_of_lt_succ i.isLt,by simpa using hi⟩

theorem jetCost_restrict (b : P1 → ℝ → ℝ) (D : ℕ) (c : ℕ → ℂ) :
    jetCost b D (pad (fun i : Fin (D+1) => c i)) = jetCost b D c := by
  have eqn (k : ℕ) (f : ℂ[X]) :
      Annihilates D (pad (fun i : Fin (D+1) => c i)) k f ↔ Annihilates D c k f := by
    by_cases h : k ≤ D ∧ f.natDegree ≤ k
    · rw [annihilates_iff h.1 h.2,annihilates_iff h.1 h.2]
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      apply iff_of_eq
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [pad,dite_eq_left (by omega)]
    · exact ⟨fun ha => (h ⟨ha.1,ha.2.1⟩).elim, fun ha => (h ⟨ha.1,ha.2.1⟩).elim⟩
  simp only [jetCost,jetCosts,eqn]

def fullCost (Φ : Ω → Point) (α : ℝ) (D : ℕ) (v : Fin (D+1) → ℂ) : ℝ :=
  ⨆ x, jetCost (envelope (Φ x) α) D (pad v)

theorem fullCost_restrict (Φ : Ω → Point) (α : ℝ) (D : ℕ) (c : ℕ → ℂ) :
    fullCost Φ α D (fun i => c i) = ⨆ x, jetCost (envelope (Φ x) α) D c := by
  simp only [fullCost,jetCost_restrict]

def windowSpace (D k : ℕ) (f : ℂ[X]) : Submodule ℂ (Fin (D+1) → ℂ) where
  carrier := {v | ∀ j ≤ D-k, ∑ i ∈ range (k+1), f.coeff i * pad v (i+j) = 0}
  zero_mem' := by simp [pad]
  add_mem' := by
    intro v w hv hw j hj
    have add (i : ℕ) : pad (v+w) i = pad v i + pad w i := by
      unfold pad
      split <;> simp
    simp only [add,mul_add,sum_add_distrib,hv j hj,hw j hj,add_zero]
  smul_mem' := by
    intro a v hv j hj
    have smul (i : ℕ) : pad (a • v) i = a * pad v i := by
      unfold pad
      split <;> simp
    simp only [smul, mul_left_comm (f.coeff _) a, ← Finset.mul_sum, hv j hj, mul_zero]

theorem windowSpace_ne_top {k : ℕ} {f : ℂ[X]} (hk : k ≤ D) (hf : f ≠ 0)
    (hf' : f.natDegree ≤ k) : windowSpace D k f ≠ ⊤ := by
  let v : Fin (D+1) → ℂ := fun i => if (i:ℕ) = f.natDegree then 1 else 0
  intro he
  have h : v ∈ windowSpace D k f := he.symm ▸ Submodule.mem_top
  have hw := h 0 (Nat.zero_le _)
  rw [sum_eq_single_of_mem f.natDegree (by simp [hf'])] at hw
  · rw [Nat.add_zero,pad,dite_eq_left (by omega)] at hw
    exact f.leadingCoeff_ne_zero.mpr hf (by simpa only [v,ite_true,mul_one, coeff_natDegree] using hw)
  intro i hi hne
  rw [mem_range] at hi
  rw [Nat.add_zero,pad,dite_eq_left (by omega)]
  simp [v,hne]

def pointSpace (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) (D : ℕ) (y : ℝ) :
    Submodule ℂ (Fin (D+1) → ℂ) :=
  if hy : y < envelope φ α none 1 then
    let S := (jet_profile φ ha ha').eligible hy
    let l := allowedLength (envelope φ α) y D
    windowSpace D (∑ p ∈ S, l p) (centerProduct S l)
  else ⊤

theorem mem_pointSpace (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D)
    {v : Fin (D+1) → ℂ} :
    v ∈ pointSpace φ ha ha' D y ↔ v = 0 ∨ jetCost (envelope φ α) D (pad v) ≤ y := by
  by_cases hv : v = 0
  · simp [hv]
  rw [or_iff_right hv]
  by_cases hy : y < envelope φ α none 1
  · rw [pointSpace,dite_eq_left hy]
    exact ((jet_profile φ ha ha').threshold_window hy
      (shares_of_limit ha ha' (point_limit φ α) hy) hD (pad_ne hv)).symm
  rw [pointSpace,dite_eq_right hy]
  exact iff_of_true Submodule.mem_top
    ((jetCost_le_top (jet_profile φ ha ha') hD _).trans (le_of_not_gt hy))

theorem pointSpace_ne_top (φ : Point) (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D)
    (hy : y < envelope φ α none 1) : pointSpace φ ha ha' D y ≠ ⊤ := by
  rw [pointSpace,dite_eq_left hy]
  exact windowSpace_ne_top ((jet_profile φ ha ha').total_length_lt hy
    (shares_of_limit ha ha' (point_limit φ α) hy) hD).le
    (centerProduct_monic _ _).ne_zero (centerProduct_degree _ _)

/-- All simultaneous sublevel tests on the same coefficient space. -/
def costSpace (Φ : Ω → Point) (ha : 0 < α) (ha' : α ≤ 1/3) (_hD : 0 < D) (y : ℝ) :
    Submodule ℂ (Fin (D+1) → ℂ) :=
  ⨅ x, pointSpace (Φ x) ha ha' D y

theorem pointCost_le (Φ : Ω → Point) (ha : 0 < α) (ha' : α ≤ 1/3) (hD : 0 < D)
    (v : Fin (D+1) → ℂ) (x : Ω) :
    jetCost (envelope (Φ x) α) D (pad v) ≤ fullCost Φ α D v :=
  le_ciSup (cost_bdd Φ (fun x => jet_profile (Φ x) ha ha') hD (pad v)) x

theorem mem_costSpace [Nonempty Ω] (Φ : Ω → Point) (ha : 0 < α) (ha' : α ≤ 1/3)
    (hD : 0 < D) {y : ℝ} {v : Fin (D+1) → ℂ} :
    v ∈ costSpace Φ ha ha' hD y ↔ v = 0 ∨ fullCost Φ α D v ≤ y := by
  by_cases hv : v = 0
  · simp [hv]
  simp only [costSpace,Submodule.mem_iInf,mem_pointSpace _ ha ha' hD,or_iff_right hv]
  exact ⟨ciSup_le,fun h x => (pointCost_le Φ ha ha' hD v x).trans h⟩

end SpechtRankExponents.Net
