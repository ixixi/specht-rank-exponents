module

public import SpechtRankExponents.TruncDrop
public import SpechtRankExponents.LimitUniform
public import SpechtRankExponents.ThresholdSum
public import SpechtRankExponents.BinaryDefs

/-! Coordinates at [1:0], actual finite prefix maxima and the
single-point specialization of the spectral envelope. -/
@[expose] public section
noncomputable section
open Finset Filter Polynomial Real SpechtRankSeparation
open InvariantTensorRank.Tensor
open scoped Classical Topology

namespace SpechtRankExponents
open Block
variable {N t J i : ℕ}

theorem jet_origin (D i : ℕ) : jet D (some 0) i = central i := by
  funext j
  simp only [jet,taylor_zero,coeff_X_pow,central,eq_comm]

theorem central_form (N : ℕ) (hi : i ≤ t/2) : T N t (t/2) (central i) = F N t i := by
  funext x y z
  simp [T, central, ite_mul, hi]

theorem head_prefix (φ : Point) (hN : 3*t ≤ N) (hj : J ≤ t/2) :
    prefixMax (fun c => formLog φ N t c / N) J = headLog φ N t (some 0) J / N := by
  have he (i : ℕ) : formLog φ N t (central i) = jetLog φ N t (some 0) i := by
    simp only [formLog,jetLog,harmonicJet,jet_origin]
  refine le_antisymm (prefixMax_le_iff.mpr ?_) ?_
  · intro i hi
    rw [he]
    exact div_le_div_of_nonneg_right (jet_head φ hN (some 0) hi hj) (Nat.cast_nonneg _)
  obtain ⟨i,hi,he'⟩ := head_realized φ N t (some 0) J
  rw [he',← he]
  exact (prefixMax_le_iff (J := J) (v := fun c => formLog φ N t c / N)).mp le_rfl i hi

namespace Binary

def rankPrefix (N t J : ℕ) : ℕ :=
  (range (J+1)).sup (fun i => rank (harmonicArray N t (t/2) (central i)))

/-- Include rank zero, with the Lean convention for the logarithm at zero. -/
theorem rank_log_mono {r s : ℕ} (h : r ≤ s) : logb 2 (r:ℝ) ≤ logb 2 (s:ℝ) := by
  by_cases hr : r = 0
  · by_cases hs : s = 0
    · simp [hr,hs]
    rw [hr,Nat.cast_zero,logb_zero]
    exact logb_nonneg (by norm_num) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs)
  have hr' : 0 < r := Nat.pos_of_ne_zero hr
  have hs' := hr'.trans_le h
  exact (logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity : (0:ℝ) < r)
    (by positivity : (0:ℝ) < s)).mpr (by exact_mod_cast h)

theorem log_rankPrefix (N t J : ℕ) :
    prefixMax (fun c => logb 2 (rank (harmonicArray N t (t/2) c)) / N) J =
      logb 2 (rankPrefix N t J) / N := by
  refine le_antisymm (prefixMax_le_iff.mpr ?_) ?_
  · intro i hi
    exact div_le_div_of_nonneg_right (rank_log_mono (le_sup
      (f := fun l => rank (harmonicArray N t (t/2) (central l)))
      (mem_range.mpr (Nat.lt_succ_iff.mpr hi)))) (Nat.cast_nonneg _)
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup (range (J+1))
    (nonempty_range_iff.mpr (by omega)) (fun l => rank (harmonicArray N t (t/2) (central l)))
  rw [rankPrefix,he]
  exact (prefixMax_le_iff (J := J) (v :=
    fun c => logb 2 (rank (harmonicArray N t (t/2) c)) / N)).mp le_rfl i
      (Nat.lt_succ_iff.mp (mem_range.mp hi))

/-- At each finite size the supremum of normalized rank logarithms
over the nonzero coefficient vectors of a prefix is a maximum. -/
theorem rank_span_maximum (N : ℕ) (hj : J ≤ t/2) :
    let v := fun c => logb 2 (rank (harmonicArray N t (t/2) c)) / N
    IsGreatest (prefixValues v (t/2) J) (sSup (prefixValues v (t/2) J)) := by
  intro v
  let I := Fin (Module.finrank ℂ (Harmonic N t))
  let a : ℕ → ℝ := fun r => logb 2 r / N
  have hf : (prefixValues v (t/2) J).Finite := by
    apply ((Set.finite_Iic (Fintype.card (Fin 3 → I))).image a).subset
    rintro x ⟨c,_,_,rfl⟩
    exact ⟨rank (harmonicArray N t (t/2) c),rank_le_card _,rfl⟩
  exact Set.Nonempty.isGreatest_csSup ⟨_,prefixMax_mem v hj⟩ hf

end Binary

theorem Block.Sizes.singleton {α : ℝ} {N t : ℕ → ℕ} {φ : Point}
    (h : Sizes α N t) (hφ : ∀ p, PointLimit φ α p) :
    JetEnvelope (fun _ : Unit => envelope φ α) (fun _ => envelope φ α none 1) := by
  have hb := profile h.pos h.stable hφ
  apply hb.singleton_envelope
  intro y hy
  exact hb.share_sum_lt hy h.large (h.valid.and h.half_pos) (fun _ => h.uniform hφ)

theorem Block.Sizes.jetEnvelope_of {α : ℝ} {N t : ℕ → ℕ} {Ω : Type*}
    {Φ : Ω → Point} (h : Sizes α N t) (hφ : ∀ ψ p, PointLimit (Φ ψ) α p)
    (hnet : ∀ ε : ℝ, 0 < ε → ∃ S : Finset Ω, ∀ ψ, ∃ φ ∈ S, ∀ p s, s ∈ Set.Icc (0:ℝ) 1 →
      envelope (Φ ψ) α p s ≤ envelope (Φ φ) α p s + ε) :
    JetEnvelope (fun ψ => envelope (Φ ψ) α) (fun ψ => envelope (Φ ψ) α none 1) :=
  ⟨fun ψ => profile h.pos h.stable (hφ ψ), fun ψ => (h.singleton (hφ ψ)).shares (), hnet⟩

end SpechtRankExponents
