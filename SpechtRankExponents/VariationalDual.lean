module

public import SpechtRankExponents.VariationalProfile
public import SpechtRankExponents.VariationalBorder

/-! The duality input and inequalities for the three harmonic ranks. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation InvariantTensorRank.Tensor Filter Topology Real
namespace SpechtRankExponents.Net
open Binary

variable {I : Type} [Fintype I] {Ω : Type*} {Φ : Ω → Point}
  {N t : ℕ} {c : ℕ → ℂ} {ε : ℝ}

theorem value_le_asymptotic (φ : Point) (X : Array I) : value φ X ≤ asymptoticRank X := by
  refine le_ciInf fun n => ?_
  have hu := value_le_rank φ (power X (n+1))
  rw [value_power] at hu
  have hv := Real.rpow_le_rpow (pow_nonneg (value_nonneg φ X) (n+1)) hu
    (by positivity : 0 ≤ ((↑(n+1 : ℕ) : ℝ)⁻¹))
  rwa [Real.pow_rpow_inv_natCast (value_nonneg φ X) (by omega)] at hv

/-- Strassen duality is used only to supply a point attaining asymptotic rank.
The reverse inequality follows from the point laws. -/
def Duality (Φ : Ω → Point) : Prop :=
  ∀ {I : Type} [Fintype I] (X : Array I), X ≠ 0 →
    ∃ x : Ω, value (Φ x) X = asymptoticRank X

theorem Duality.nonempty (hd : Duality Φ) : Nonempty Ω := by
  have h : (fun _ : Fin 3 → Unit => (1 : ℂ)) ≠ 0 := by
    intro he
    have hu : (1 : ℂ) = 0 := congrFun he (fun _ => ())
    exact one_ne_zero hu
  obtain ⟨x,_⟩ := hd _ h
  exact ⟨x⟩

theorem asymptotic_extension (hd : Duality Φ)
    (hN : 3*t ≤ N) (hc : ∃ i ≤ t/2, c i ≠ 0) :
    asymptoticRank (extension N t (t/2) c) =
      asymptoticRank (harmonicArray N t (t/2) c) := by
  obtain ⟨x⟩ := hd.nonempty
  have hh : 1 ≤ value (Φ x) (harmonicArray N t (t/2) c) := form_one_le (Φ x) hN hc
  have he : 1 ≤ value (Φ x) (extension N t (t/2) c) := by
    rw [value_extension]
    exact hh
  obtain ⟨y,hy⟩ := hd _ (ne_of_one_le he)
  obtain ⟨z,hz⟩ := hd _ (ne_of_one_le hh)
  refine le_antisymm ?_ ?_
  · rw [← hy,value_extension]
    exact value_le_asymptotic (Φ y) (harmonicArray N t (t/2) c)
  · have hu := value_le_asymptotic (Φ z) (extension N t (t/2) c)
    rwa [value_extension,← value_harmonicArray,hz] at hu

theorem formLog_le_of_asymptotic_le (φ : Point) (hN : 3*t ≤ N)
    (hc : ∃ i ≤ t/2, c i ≠ 0) {r : ℝ}
    (hr : asymptoticRank (harmonicArray N t (t/2) c) ≤ r) :
    formLog φ N t c / N ≤ logb 2 r / N := by
  have hu := (value_le_asymptotic φ (harmonicArray N t (t/2) c)).trans hr
  rw [value_harmonicArray] at hu
  have hp := zero_lt_one.trans_le (form_one_le φ hN hc)
  exact div_le_div_of_nonneg_right
    ((logb_le_logb (by norm_num : (1:ℝ) < 2) hp (hp.trans_le hu)).mpr hu)
    (Nat.cast_nonneg _)

theorem formLog_le_asymptotic (φ : Point) (hN : 3*t ≤ N) (hc : ∃ i ≤ t/2, c i ≠ 0) :
    formLog φ N t c / N ≤ logb 2 (asymptoticRank (harmonicArray N t (t/2) c)) / N :=
  formLog_le_of_asymptotic_le φ hN hc le_rfl

theorem formLog_le_border (φ : Point) (hN : 3*t ≤ N) (hc : ∃ i ≤ t/2, c i ≠ 0) :
    formLog φ N t c / N ≤ logb 2 (borderRank (harmonicArray N t (t/2) c)) / N :=
  formLog_le_of_asymptotic_le φ hN hc (asymptotic_le_border _)

theorem formLog_le_rank (φ : Point) (hN : 3*t ≤ N) (hc : ∃ i ≤ t/2, c i ≠ 0) :
    formLog φ N t c / N ≤ logb 2 (rank (harmonicArray N t (t/2) c)) / N :=
  formLog_le_of_asymptotic_le φ hN hc (asymptotic_le_rank _)

/-- At a single size cutoff for all inputs, some point attains the ordinary
rank exponent up to the comparison error. -/
theorem rank_attained (hd : Duality Φ) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ N t : ℕ, m ≤ N → 3*t ≤ N → ∀ c : ℕ → ℂ, (∃ i ≤ t/2, c i ≠ 0) →
      ∃ x : Ω, logb 2 (rank (harmonicArray N t (t/2) c)) / N ≤
        formLog (Φ x) N t c / N + ε := by
  obtain ⟨m,hm⟩ := compare_rank (Fin 2) hε
  refine ⟨m,?_⟩
  intro N t hn ht c hc
  obtain ⟨y⟩ := hd.nonempty
  have he : 1 ≤ value (Φ y) (extension N t (t/2) c) := by
    rw [value_extension]
    exact form_one_le _ ht hc
  have hv := ne_of_one_le he
  have hu := hm N hn _ (invariant_extension N t (t/2) c) hv
  obtain ⟨x,hx⟩ := hd _ hv
  rw [rank_extension,← hx,value_extension] at hu
  exact ⟨x,hu⟩

end SpechtRankExponents.Net
