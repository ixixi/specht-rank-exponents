module

public import InvariantTensorRank.MixedPowers

@[expose] public section
noncomputable section
namespace InvariantTensorRank

variable {E B : Type*} [Field E] [Fintype B]

/-- Some coordinate restriction is an isomorphism on the given subspace. -/
theorem pivot_map (W : Submodule E (B → E)) :
    ∃ (r : ℕ) (i : Fin r → B), r ≤ Module.finrank E W ∧
      Function.Bijective (fun x : W => fun j => x.val (i j)) := by
  classical
  let f : B → Module.Dual E W := fun b => (LinearMap.proj b).comp W.subtype
  let T := Submodule.span E (Set.range f)
  let r := Module.finrank E T
  obtain ⟨v,hv,hspan,_⟩ := Submodule.exists_fun_fin_finrank_span_eq E (Set.range f)
  choose i hi using hv
  let P : W →ₗ[E] (Fin r → E) := LinearMap.pi fun j => f (i j)
  have hinj : Function.Injective P := by
    intro x y he
    have h : ∀ l ∈ T, l x = l y := by
      intro l hl
      change l ∈ Submodule.span E (Set.range f) at hl
      rw [← hspan] at hl
      induction hl using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨j,rfl⟩ := ha
        rw [← hi j]
        exact congrFun he j
      | zero => rfl
      | add _ _ _ _ hx hy => simp [hx,hy]
      | smul _ _ _ hx => simp [hx]
    exact Subtype.ext (funext fun b => h (f b) (Submodule.subset_span ⟨b,rfl⟩))
  have hr : r ≤ Module.finrank E W :=
    T.finrank_le.trans_eq Subspace.dual_finrank_eq
  have heq : Module.finrank E W = Module.finrank E (Fin r → E) := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj)
    simpa only [Module.finrank_pi, Fintype.card_fin] using hr
  refine ⟨r,i,hr,hinj,?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj

omit [Fintype B] in
theorem stable_span {S : Set (B → E)} (σ : E →+* E) (h : ∀ x ∈ S, σ ∘ x ∈ S)
    {y : B → E} (hy : y ∈ Submodule.span E S) : σ ∘ y ∈ Submodule.span E S := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (h x hx)
  | zero =>
    have hh : σ ∘ (0 : B → E) = 0 := by ext; simp
    rw [hh]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have hh : σ ∘ (x+y) = (σ ∘ x) + (σ ∘ y) := by ext; simp
    rw [hh]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have hh : σ ∘ (a • x) = σ a • (σ ∘ x) := by ext; simp
    rw [hh]
    exact Submodule.smul_mem _ _ hx

/-- The same pivot equations define this span over the base field. -/
theorem fixed_rows {K : Type*} [Field K] [Algebra K E] [IsGalois K E]
    {S : Set (B → E)} (h : ∀ (σ : E ≃ₐ[K] E), ∀ x ∈ S, σ ∘ x ∈ S) :
    ∃ (r : ℕ) (i : Fin r → B) (Y : Fin r → B → K), r ≤ Module.finrank E (Submodule.span E S) ∧
      (∀ j, algebraMap K E ∘ Y j ∈ Submodule.span E S) ∧
      ∀ x ∈ Submodule.span E S, ∀ b, x b = ∑ j, x (i j) * algebraMap K E (Y j b) := by
  let W := Submodule.span E S
  obtain ⟨r,i,hr,hinj,hsurj⟩ := pivot_map W
  choose v hv using fun j : Fin r => hsurj (fun k => if k = j then 1 else 0)
  have hval (j k : Fin r) : (v j).val (i k) = if k = j then 1 else 0 := congrFun (hv j) k
  have fixed (j : Fin r) (b : B) : ∃ x : K, algebraMap K E x = (v j).val b := by
    apply (IntermediateField.mem_bot (F := K)).mp
    apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
    intro σ
    have hs : σ ∘ (v j).val ∈ W :=
      stable_span σ.toAlgHom.toRingHom (h σ) (v j).property
    have hh : (⟨σ ∘ (v j).val,hs⟩ : W) = v j := by
      apply hinj
      funext k
      change σ ((v j).val (i k)) = (v j).val (i k)
      simp [hval, apply_ite]
    exact congrFun (congrArg Subtype.val hh) b
  choose Y hY using fixed
  have he (j : Fin r) : algebraMap K E ∘ Y j = (v j).val := funext (hY j)
  refine ⟨r,i,Y,hr,fun j => by rw [he]; exact (v j).property,fun x hx b => ?_⟩
  let y := ∑ j, x (i j) • (v j).val
  have hy : y ∈ W := W.sum_mem fun j _ => W.smul_mem _ (v j).property
  have hh : (⟨x,hx⟩ : W) = ⟨y,hy⟩ := by
    apply hinj
    funext k
    change x (i k) = y (i k)
    simp [y, Finset.sum_apply, hval]
  have he' : x = y := congrArg Subtype.val hh
  exact (congrFun he' b).trans (by simp [y, Finset.sum_apply, hY])

namespace Tensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {I : ι → Type*} [∀ i, Fintype (I i)]

theorem asymptotic_span (L : (B → E) →ₗ[E] ((∀ i, I i) → E))
    {S : Set (B → E)} {z : ℝ} (hz : 1 ≤ z) (h : ∀ x ∈ S, asymptoticRank (L x) < z)
    {y : B → E} (hy : y ∈ Submodule.span E S) :
    asymptoticRank (L y) ≤ Module.finrank E (Submodule.span E S) * z := by
  classical
  obtain ⟨c,hc,hs,rfl⟩ := Submodule.mem_span_set_iff_exists_finsupp_le_finrank.mp hy
  rw [Finsupp.sum, map_sum, ← Finset.sum_attach]
  refine (asymptotic_sum _ hz ?_).trans ?_
  · intro j
    rw [map_smul]
    exact (asymptotic_smul _ _).trans_lt (h _ (hs j.property))
  · rw [Fintype.card_coe]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

end Tensor
end InvariantTensorRank
