module

public import SpechtRankExponents.CostFlag

/-! A greedy adapted basis with a prescribed property. This permits
descent on individual sublevels before constructing a common basis. -/
@[expose] public section
noncomputable section
open Module Submodule
namespace SpechtRankExponents.IsCostFlag

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {F : V → ℝ} {U : ℝ → Submodule ℂ V} {P : V → Prop}

/-- In an adapted basis the occupied weights are bounded by the cost.
The opposite inequality follows from membership in the weak sublevel
at the largest occupied weight. -/
theorem weight_formula (h : IsCostFlag F U) {ι : Type*} (B : Basis ι ℂ V)
    (had : ∀ v, v ∈ span ℂ (B '' {i | F (B i) ≤ F v})) (v : V) (hv : v ≠ 0) :
    IsGreatest {z | ∃ i, B.repr v i ≠ 0 ∧ F (B i) = z} (F v) := by
  have hub (i : ι) (hi : B.repr v i ≠ 0) : F (B i) ≤ F v :=
    B.mem_span_image.mp (had v) (Finsupp.mem_support_iff.mpr hi)
  refine ⟨?_,by rintro _ ⟨i,hi,rfl⟩; exact hub i hi⟩
  have hn : (B.repr v).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr ((map_ne_zero_iff B.repr B.repr.injective).mpr hv)
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' hn (fun j => F (B j))
  refine ⟨i,Finsupp.mem_support_iff.mp hi,le_antisymm
    (hub i (Finsupp.mem_support_iff.mp hi)) ?_⟩
  have hs : span ℂ (B '' ↑(B.repr v).support) ≤ U (F (B i)) := by
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact h.mpr (Or.inr ((Finset.le_sup' (fun k => F (B k)) hj).trans he.le))
  exact (h.mp (hs (B.mem_span_repr_support v))).resolve_left hv

variable [FiniteDimensional ℂ V]

/-- A cheapest vector outside a proper subspace can be chosen among
the prescribed generators of its weak sublevel. -/
theorem next_vector (h : IsCostFlag F U)
    (hp : ∀ y, U y ≤ span ℂ {v | v ∈ U y ∧ P v})
    (W : Submodule ℂ V) (hW : W < ⊤) :
    ∃ v, v ∉ W ∧ P v ∧ ∀ w, w ∉ W → F v ≤ F w := by
  let s := {z | ∃ v : V, v ∉ W ∧ F v = z}
  have hs : s.Finite := h.levels.1.subset (by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨v,fun he => hv (he.symm ▸ W.zero_mem),rfl⟩)
  obtain ⟨x,_,hx⟩ := IsConcreteLE.exists_of_lt hW
  obtain ⟨⟨u,hu,he⟩,hmin⟩ := hs.isCompact.isLeast_sInf ⟨F x,x,hx,rfl⟩
  have hgen : ¬ ({v | v ∈ U (F u) ∧ P v} : Set V) ⊆ W := by
    intro hle
    exact hu (span_le.mpr hle (hp _ (h.mpr (Or.inr le_rfl))))
  obtain ⟨v,⟨hv,hp'⟩,hvW⟩ := Set.not_subset.mp hgen
  have hne : v ≠ 0 := fun he => hvW (he.symm ▸ W.zero_mem)
  refine ⟨v,hvW,hp',fun w hw => ?_⟩
  exact ((h.mp hv).resolve_left hne).trans
    (he.le.trans (hmin (show F w ∈ s from ⟨w,hw,rfl⟩)))

/-- Maintain both optimality outside the current span and adaptation
inside it. The latter property allows repeated weights. -/
theorem greedy (h : IsCostFlag F U)
    (hp : ∀ y, U y ≤ span ℂ {v | v ∈ U y ∧ P v}) (n : ℕ) (hn : n ≤ finrank ℂ V) :
    ∃ b : Fin n → V, LinearIndependent ℂ b ∧ (∀ i, P (b i)) ∧
      Monotone (fun i => F (b i)) ∧
      (∀ v, v ∉ span ℂ (Set.range b) → ∀ i, F (b i) ≤ F v) ∧
      ∀ v ∈ span ℂ (Set.range b), v ∈ span ℂ (b '' {i | F (b i) ≤ F v}) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0,linearIndependent_empty_type,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun _ _ i => Fin.elim0 i,?_⟩
    simp
  | succ n ih =>
    obtain ⟨b,hb,hP,hm,hlo,had⟩ := ih (by omega)
    have hW : span ℂ (Set.range b) < ⊤ := by
      apply lt_top_of_finrank_lt_finrank
      rwa [finrank_span_eq_card hb,Fintype.card_fin]
    obtain ⟨x,hx,hpx,hmin⟩ := h.next_vector hp _ hW
    let b' : Fin (n+1) → V := Fin.snoc b x
    have hle (i : Fin (n+1)) : F (b' i) ≤ F x := by
      cases i using Fin.lastCases with
      | last => simp [b']
      | cast i => simpa [b'] using hlo x hx i
    refine ⟨b',hb.finSnoc hx,?_,?_,?_,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa [b'] using hpx
      | cast i => simpa [b'] using hP i
    · intro i j hij
      cases j using Fin.lastCases with
      | last => simpa [b'] using hle i
      | cast j =>
        cases i using Fin.lastCases with
        | last => exact ((Fin.castSucc_lt_last j).not_ge hij).elim
        | cast i => simpa [b'] using hm (Fin.castSucc_le_castSucc_iff.mp hij)
    · intro v hv i
      refine (hle i).trans (hmin v fun hmem => hv (span_mono ?_ hmem))
      rw [show Set.range b' = insert x (Set.range b) from Fin.range_snoc b x]
      exact Set.subset_insert _ _
    intro v hv
    by_cases hold : v ∈ span ℂ (Set.range b)
    · apply span_mono _ (had v hold)
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨i.castSucc,by simpa [b'] using hi,by simp [b']⟩
    apply span_mono _ hv
    rintro _ ⟨i,rfl⟩
    exact ⟨i,(hle i).trans (hmin _ hold),rfl⟩

theorem adapted_basis (h : IsCostFlag F U)
    (hp : ∀ y, U y ≤ span ℂ {v | v ∈ U y ∧ P v}) {n : ℕ} (hn : n = finrank ℂ V) :
    ∃ B : Basis (Fin n) ℂ V, (∀ i, P (B i)) ∧ Monotone (fun i => F (B i)) ∧
      ∀ v, v ≠ 0 → IsGreatest {z | ∃ i, B.repr v i ≠ 0 ∧ F (B i) = z} (F v) := by
  obtain ⟨b,hb,hP,hm,_,had⟩ := h.greedy hp n hn.le
  have ht := hb.span_eq_top_of_card_eq_finrank' (by rwa [Fintype.card_fin])
  let B := Basis.mk hb ht.ge
  refine ⟨B,?_,?_,h.weight_formula B ?_⟩
  · simpa only [B,Basis.mk_apply] using hP
  · simpa only [B,Basis.mk_apply] using hm
  intro v
  simpa only [B,Basis.coe_mk] using had v (ht.symm ▸ Submodule.mem_top)

end SpechtRankExponents.IsCostFlag
