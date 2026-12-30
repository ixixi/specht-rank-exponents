module

public import SpechtRankExponents.Net
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Complex border rank, symmetric powers and the asymptotic lower bound. -/
@[expose] public section
noncomputable section
open scoped Classical
open InvariantTensorRank InvariantTensorRank.Tensor InvariantTensorRank.Word
open Topology Filter
namespace SpechtRankExponents.Net

variable {I : Type} [Fintype I]

/-- Border rank using the usual complex topology on finite arrays. -/
def borderRank (X : Array I) : ℕ :=
  Nat.find (show ∃ r : ℕ, X ∈ closure {Y : Array I | rank Y ≤ r} from
    ⟨rank X,subset_closure (show rank X ≤ rank X from le_rfl)⟩)

theorem border_mem (X : Array I) :
    X ∈ closure {Y : Array I | rank Y ≤ borderRank X} :=
  Nat.find_spec (show ∃ r : ℕ, X ∈ closure {Y : Array I | rank Y ≤ r} from
    ⟨rank X,subset_closure (show rank X ≤ rank X from le_rfl)⟩)

theorem border_le_rank (X : Array I) : borderRank X ≤ rank X :=
  Nat.find_min' (show ∃ r : ℕ, X ∈ closure {Y : Array I | rank Y ≤ r} from
    ⟨rank X,subset_closure (show rank X ≤ rank X from le_rfl)⟩) (subset_closure (show rank X ≤ rank X from le_rfl))

omit [Fintype I] in
/-- Record a tensor power by its coordinates on joint letter counts. -/
def powerTable (j : ℕ) (X : Array I) (s : Sym (Fin 3 → I) j) : ℂ :=
  ∏ i, X (rep s i)

omit [Fintype I] in
def readTable (I : Type) (j : ℕ) :
    (Sym (Fin 3 → I) j → ℂ) →ₗ[ℂ] Array (Fin j → I) where
  toFun := fun p x => p (profile fun l i => x i l)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

omit [Fintype I] in
theorem read_powerTable (j : ℕ) (X : Array I) :
    readTable I j (powerTable j X) = power X j := by
  funext x
  let w : Fin j → Fin 3 → I := fun l i => x i l
  obtain ⟨σ,he⟩ := perm_of_profile (profile_rep (profile w))
  change (∏ l, X (rep (profile w) l)) = ∏ l, X (w l)
  rw [← he]
  exact Equiv.prod_comp σ (fun l => X (w l))

omit [Fintype I] in
theorem powerTable_continuous (j : ℕ) : Continuous (powerTable (I := I) j) := by
  exact continuous_pi fun s => continuous_finsetProd _ fun i _ => continuous_apply (rep s i)

/-- The compression dimension is exactly the number of joint profiles. -/
theorem border_power_bound {X : Array I} {r : ℕ}
    (h : X ∈ closure {Y : Array I | rank Y ≤ r}) (j : ℕ) :
    (rank (power X j) : ℝ) ≤
      ((Fintype.card (Fin 3 → I) + j - 1).choose j : ℝ) * (r : ℝ)^j := by
  let S := powerTable j '' {Y : Array I | rank Y ≤ r}
  let V := Submodule.span ℂ S
  have he : powerTable j X ∈ V := by
    have hh : powerTable j X ∈ closure S :=
      image_closure_subset_closure_image (powerTable_continuous j) ⟨X,h,rfl⟩
    exact closure_minimal (show S ⊆ V from Submodule.subset_span)
      V.closed_of_finiteDimensional hh
  have hb : ∀ p ∈ S, (rank (readTable I j p) : ℝ) ≤ (r : ℝ)^j := by
    rintro _ ⟨Y,hY,rfl⟩
    rw [read_powerTable, ← Nat.cast_pow]
    exact Nat.cast_le.mpr ((rank_power Y j).trans (Nat.pow_le_pow_left hY j))
  have hspan := rank_span (I := legs (Fin j → I)) (readTable I j) he (by positivity) hb
  rw [read_powerTable, profile_card] at hspan
  exact hspan

/-- For any u>1, choose a positive power with at most u^j joint profiles. -/
theorem asymptotic_le_border_mul (X : Array I) {u : ℝ} (hu : 1 < u) :
    asymptoticRank X ≤ u * borderRank X := by
  obtain ⟨j,hj,hs⟩ := Block.choose_block (Fin 3 → I) hu
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [profile_card] at hs
  have hb := (border_power_bound (border_mem X) (n+1)).trans
    (mul_le_mul_of_nonneg_right hs (show 0 ≤ (borderRank X : ℝ)^(n+1) by positivity))
  rw [← mul_pow] at hb
  refine ciInf_le_of_le (root_bdd X) n ?_
  have hr := Real.rpow_le_rpow (by positivity) hb (show 0 ≤ ((↑(n+1 : ℕ) : ℝ)⁻¹) by positivity)
  rwa [Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hr

theorem asymptotic_le_border (X : Array I) : asymptoticRank X ≤ borderRank X := by
  have ht : Tendsto (fun u : ℝ => u * (borderRank X : ℝ)) (𝓝[>] 1)
      (𝓝 (1 * (borderRank X : ℝ))) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
  rw [one_mul] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact asymptotic_le_border_mul X hu

end SpechtRankExponents.Net
