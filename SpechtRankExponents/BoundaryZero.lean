module
public import SpechtRankExponents.BlockPrices
public import SpechtRankSeparation.SpectralWeights

/-! The first harmonic coefficient degenerates to a diagonal of length
at least one twenty-fifth of the full size of its layer. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Finset
open scoped Classical

namespace SpechtRankExponents.Block

variable {N t i : ℕ}

theorem origin_jet (hi : i ≤ t/2) : harmonicJet N t (some 0) i = F N t i := by
  funext x y z
  simp [harmonicJet,T,jet,Polynomial.coeff_X_pow,ite_mul,hi]

/-- The wire weights are the negatives of the two forward pivots and
twice the reverse pivot. Their sum is zero exactly on the diagonal of
the nonzero support. -/
theorem origin_diagonal (h : 20*t ≤ 7*N) :
    ∃ (k : ℕ) (X Y : Fin k → Wire (Harmonic N t) Unit), N.choose t ≤ 25*k ∧
      Weighted (F N t 0) (fun i j l => if i=j ∧ j=l then 1 else 0) X Y X := by
  obtain ⟨k,f,U,V,hk,hinj,hdiag,htri⟩ := Pivot.triangular h
  let X : Fin k → Wire (Harmonic N t) Unit := fun i => ⟨U i,-f i,fun _ => 1⟩
  let Y : Fin k → Wire (Harmonic N t) Unit := fun i => ⟨V i,2*f i,fun _ => 1⟩
  refine ⟨k,X,Y,hk,?_⟩
  intro i j l
  simpa only [X,Y,Fintype.sum_unique,one_mul,Order.lower] using
    (Order.lower_lead (pivot_lead hinj hdiag htri i j l))

theorem origin_F_lower (φ : Point) (h : 20*t ≤ 7*N) :
    (N.choose t : ℝ) ≤ 25 * φ.price N t (F N t 0) := by
  obtain ⟨k,X,Y,hk,hw⟩ := origin_diagonal h
  have hu : φ.AtMost (F N t 0) (φ.price N t (F N t 0)) := by
    rw [← origin_jet (Nat.zero_le _)]
    exact φ.price_upper
  have hv := φ.weighted hu X Y X hw
  have hd : φ.val (fun i j l : Fin k => if i=j ∧ j=l then 1 else 0) = Fintype.card (Fin k) := by
    rw [← φ.diagonal]
    apply congrArg φ.val
    funext i j l
    by_cases he : i=j ∧ j=l <;> simp only [he,↓reduceIte]
  rw [hd,Fintype.card_fin,Fintype.card_unit,Nat.cast_one,one_mul] at hv
  exact le_trans (by exact_mod_cast hk) (mul_le_mul_of_nonneg_left hv (by norm_num))

theorem eval_zero_lower (φ : Point) (h : 3*t ≤ N) :
    (N.choose t : ℝ) ≤ 25 * φ.price N t (harmonicJet N t (some 0) 0) := by
  rw [origin_jet (Nat.zero_le _)]
  exact origin_F_lower φ (by omega)

end SpechtRankExponents.Block
