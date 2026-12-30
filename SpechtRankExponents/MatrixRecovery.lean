module

public import SpechtRankExponents.MatrixWords

/-! Recovering a tensor from inclusions between coordinate spans. -/
@[expose] public section
noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace SpechtRankExponents.MatrixTest

variable {W L : Type} [Fintype W] [Fintype L]

def counts (r u : L → W) : W × W →₀ ℕ :=
  ∑ i, Finsupp.single (r i,u i) 1

omit [Fintype W] in
theorem perm_of_counts {r u s t : L → W} (h : counts r u = counts s t) :
    ∃ σ : Equiv.Perm L, r = s ∘ σ ∧ u = t ∘ σ := by
  let pair (a b : L → W) (i : L) := (a i,b i)
  have hc (a b : L → W) (x : W × W) :
      Fintype.card {i // pair a b i = x} = counts a b x := by
    rw [Fintype.card_subtype,counts,Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply,pair,sum_boole,Nat.cast_id]
  let e (x : W × W) : {i // pair r u i = x} ≃ {i // pair s t i = x} :=
    Fintype.equivOfCardEq (by rw [hc,hc,h])
  let σ := (Equiv.sigmaFiberEquiv (pair r u)).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv (pair s t)))
  have he (i : L) : (s (σ i),t (σ i)) = (r i,u i) :=
    (e (r i,u i) ⟨i,rfl⟩).property
  exact ⟨σ,funext (fun i => (congrArg Prod.fst (he i)).symm),
    funext (fun i => (congrArg Prod.snd (he i)).symm)⟩

theorem orbit_functional (a : (L → W) → (L → W) → ℂ)
    (ha : ∀ r u s t, counts r u = counts s t → a r u = a s t) :
    ∃ f : Ring W →ₗ[ℂ] ℂ, ∀ r u : L → W, f (∏ i, X (r i,u i)) = a r u := by
  let b (d : W × W →₀ ℕ) :=
    if h : ∃ p : (L → W) × (L → W), counts p.1 p.2 = d then
      a h.choose.1 h.choose.2 else 0
  have hb (r u : L → W) : b (counts r u) = a r u := by
    have h : ∃ p : (L → W) × (L → W), counts p.1 p.2 = counts r u := ⟨(r,u),rfl⟩
    unfold b
    rw [dite_eq_left h]
    exact ha _ _ _ _ h.choose_spec
  let B := basisMonomials (W × W) ℂ
  have he (r u : L → W) : (∏ i, X (r i,u i) : Ring W) = B (counts r u) := by
    unfold B
    simp only [coe_basisMonomials,counts,monomial_sum_one]
    rfl
  refine ⟨B.constr ℂ b,fun r u => ?_⟩
  rw [he,B.constr_basis,hb]

theorem expand_reorder (x : Packet W L) (σ : Equiv.Perm L) : reorder σ.symm x =
    ∑ u, x u • pureWord (u ∘ σ) := by
  funext t
  rw [Finset.sum_apply,sum_eq_single (t ∘ σ.symm)]
  · simp [reorder,pureWord,Function.comp_def]
  · intro u _ hu
    have h : t ≠ u ∘ σ := by
      intro ht
      apply hu
      funext i
      simp [ht]
    simp [pureWord,h]
  · simp

/-- A single functional on the matrix variables represents the sum of
the conjugates of a linear endomorphism. -/
theorem readout (P : Packet W L →ₗ[ℂ] Packet W L) :
    ∃ f : Ring W →ₗ[ℂ] ℂ, ∀ (x : Packet W L) (r : L → W),
      f (coord x r) = ∑ σ : Equiv.Perm L, P (reorder σ.symm x) (r ∘ σ) := by
  let a (r u : L → W) := ∑ σ : Equiv.Perm L, P (pureWord (u ∘ σ)) (r ∘ σ)
  have ha (r u s t : L → W) (h : counts r u = counts s t) : a r u = a s t := by
    obtain ⟨σ,rfl,rfl⟩ := perm_of_counts h
    exact Equiv.sum_comp (Equiv.mulLeft σ) (fun (e : Equiv.Perm L) => P (pureWord (t ∘ e)) (s ∘ e))
  obtain ⟨f,hf⟩ := orbit_functional a ha
  refine ⟨f,fun x r => ?_⟩
  unfold coord test
  simp only [expand_reorder,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm (s := (univ : Finset (Equiv.Perm L)))]
  apply sum_congr rfl
  intro u _
  rw [← smul_eq_C_mul,map_smul,hf,smul_eq_mul]
  exact mul_sum _ _ _

def orbitSet (S : Set (Packet W L)) : Set (Packet W L) :=
  {z | ∃ y ∈ S, ∃ σ : Equiv.Perm L, z = reorder σ y}

def coordinateSet (S : Set (Packet W L)) : Set (Ring W) :=
  {z | ∃ y ∈ S, ∃ r, z = coord y r}

omit [Fintype L] [Fintype W] in
theorem orbit_stable (S : Set (Packet W L)) (σ : Equiv.Perm L) {x : Packet W L}
    (hx : x ∈ Submodule.span ℂ (orbitSet S)) :
    reorder σ x ∈ Submodule.span ℂ (orbitSet S) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy,τ,rfl⟩ := hx
    exact Submodule.subset_span ⟨y,hy,τ.trans σ,rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ a hx

/-- The only permutations needed are simultaneous permutations of positions.
Their number does not enter the later price bound. -/
theorem recover {x : Packet W L} {S : Set (Packet W L)}
    (h : ∀ r, coord x r ∈ Submodule.span ℂ (coordinateSet S)) :
    x ∈ Submodule.span ℂ (orbitSet S) := by
  let U := Submodule.span ℂ (orbitSet S)
  obtain ⟨V,hV⟩ := U.exists_isCompl
  let P := V.projection U hV.symm
  obtain ⟨f,hf⟩ := readout P
  have hz : Submodule.span ℂ (coordinateSet S) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,r,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,hf]
    apply sum_eq_zero
    intro σ _
    have hm : reorder σ.symm z ∈ U := Submodule.subset_span ⟨z,hz,σ.symm,rfl⟩
    exact congrFun ((Submodule.projection_apply_eq_zero_iff hV.symm).mpr hm) _
  let y (σ : Equiv.Perm L) := reorder σ (P (reorder σ.symm x))
  have hsum : ∑ σ, y σ = 0 := by
    funext r
    rw [Finset.sum_apply]
    exact (hf x r).symm.trans (LinearMap.mem_ker.mp (hz (h r)))
  have hm : ∑ σ, (x - y σ) ∈ U := by
    apply U.sum_mem
    intro σ _
    have h0 := orbit_stable S σ (Submodule.sub_projection_mem hV.symm (reorder σ.symm x))
    have hr : reorder σ (reorder σ.symm x) = x := by
      funext u
      simp [reorder,Function.comp_def]
    change reorder σ (reorder σ.symm x) - y σ ∈ U at h0
    rwa [hr] at h0
  rw [sum_sub_distrib,hsum,sub_zero,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ] at hm
  exact (U.smul_mem_iff (by exact_mod_cast Fintype.card_ne_zero (α := Equiv.Perm L) :
    (Fintype.card (Equiv.Perm L) : ℂ) ≠ 0)).mp hm

end SpechtRankExponents.MatrixTest
