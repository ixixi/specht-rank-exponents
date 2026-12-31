module

public import SpechtRankExponents.Duality.Point
public import SpechtRankExponents.RationalFlagPoint
public import SpechtRankExponents.VariationalDual
public import InvariantTensorRank.Descent

/-! Strassen duality in the conventions of the rank formula. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation InvariantTensorRank.Tensor
namespace SpechtRankExponents.Net

variable {I : Type} [Fintype I]

theorem power_decomposition (X : Array I) (n r : ℕ)
    (a b c : Fin r → (Fin n → I) → ℂ)
    (h : ∀ x y z, ∏ k, X ![x k,y k,z k] = ∑ i, a i x * b i y * c i z) :
    rank (power X n) ≤ r := by
  apply InvariantTensorRank.Tensor.rank_le
  refine ⟨fun _ => 1,fun i => ![a i,b i,c i],fun x => ?_⟩
  refine Eq.trans ?_ ((h (x 0) (x 1) (x 2)).trans ?_)
  · unfold power
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [vec_eta (fun i => x i k)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [Fin.prod_univ_succ,mul_assoc]

theorem asPoint_directSum (F : SpechtRankExponents.Duality.S →+* ℝ)
    (h : ∀ a b, SpechtRankExponents.Duality.restrict a b → F a ≤ F b) :
    DirectSumAdditive (SpechtRankExponents.Duality.asPoint F h) := by
  intro I J K L M N _ _ _ _ _ _ f g
  exact SpechtRankExponents.Duality.asPoint_add F h f g

/-- Every nonzero complex three-leg array has a direct-sum additive
spectral point whose value equals its asymptotic rank. -/
theorem classicalDuality : Duality classicalSpectrum := by
  intro I _ X hX
  have lower : ∀ n r : ℕ, 0 < n → ∀ a b c : Fin r → (Fin n → I) → ℂ,
      (∀ x y z, ∏ k, X ![x k,y k,z k] = ∑ i, a i x * b i y * c i z) →
      (asymptoticRank X)^n ≤ (r:ℝ) := by
    intro n r hn a b c h
    exact (asymptotic_pow X hn).trans (Nat.cast_le.mpr (power_decomposition X n r a b c h))
  obtain ⟨F,h,hF⟩ := SpechtRankExponents.Duality.character_of_power_bound
    (fun i j k => X ![i,j,k]) (one_le_asymptotic hX) lower
  let φ := SpechtRankExponents.Duality.asPoint F h
  exact ⟨⟨φ,asPoint_directSum F h⟩,le_antisymm (value_le_asymptotic φ X) hF⟩

end SpechtRankExponents.Net
