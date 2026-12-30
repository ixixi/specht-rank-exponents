module

public import SpechtRankExponents.BlockJoin

/-! Extracting a monomial with one triple of harmonic inputs. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation SpechtRankSeparation.Split SpechtRankSeparation.Pools Finset Polynomial
open scoped Classical

namespace SpechtRankExponents.Block

variable {N n t j : ℕ}

theorem pin_zero (hN : 3*t ≤ N) :
    ∃ x : Harmonic N t, ∀ i, F N t i x x x = if i = 0 then (-6)^t else 0 := by
  induction t generalizing N with
  | zero =>
    refine ⟨vac N,fun i => ?_⟩
    by_cases hi : i = 0
    · simp [hi,F,vac]
    · rw [F_above _ _ _ (by omega), ite_eq_right hi]
  | succ k ih =>
    obtain ⟨x,hx⟩ := ih (N := N-3) (by omega)
    let e := (finCongr (by omega : N = 3+(N-3))).trans finSumFinEquiv.symm
    refine ⟨join e (by omega : k+1 = 1+k) threeVector x, fun i => ?_⟩
    rw [join_F, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · rw [three_eval,Nat.sub_zero,hx,pow_succ']
      split <;> simp
    · intro a _ ha
      rw [F_above _ _ _ (by omega), zero_mul]

theorem pin (hN : 3*t ≤ N) (hj : 2*j ≤ t) :
    ∃ x y z : Harmonic N t, ∀ i,
      F N t i x y z = if i=j then (-6)^(t-2*j) else 0 := by
  obtain ⟨x,y,z,h⟩ := Active.padding j
  obtain ⟨u,hu⟩ := pin_zero (show 3*(t-2*j) ≤ N-6*j by omega)
  let e := (finCongr (by omega : N = 6*j+(N-6*j))).trans finSumFinEquiv.symm
  have he : t = 2*j+(t-2*j) := by omega
  refine ⟨join e he x u,join e he y u,join e he z u,fun i => ?_⟩
  rw [join_F]
  by_cases hji : j ≤ i
  · rw [sum_eq_single_of_mem j (mem_range.mpr (by omega)), h, hu]
    · simp [show i-j=0 ↔ i=j by omega]
    · intro a _ ha
      rw [h, ite_eq_right ha, zero_mul]
  · rw [sum_eq_zero, ite_eq_right (by omega)]
    intro a ha
    have := mem_range.mp ha
    rw [h, ite_eq_right (by omega), zero_mul]

theorem pin_scalar (hN : 3*t ≤ N) (hj : 2*j ≤ t) (c : ℂ) :
    ∃ x y z : Harmonic N t, ∀ i, F N t i x y z = if i=j then c else 0 := by
  obtain ⟨x,y,z,h⟩ := pin hN hj
  have hu : (-6:ℂ)^(t-2*j) ≠ 0 := pow_ne_zero _ (by norm_num)
  let a := c / (-6)^(t-2*j)
  refine ⟨a • x + 0,y,z,fun i => ?_⟩
  rw [F_first, h]
  have h₀ : F N t i 0 y z = 0 := by simp [F]
  rw [h₀, add_zero]
  split
  · exact div_mul_cancel₀ c hu
  · exact mul_zero _

theorem pin_binary (hN : 3*t ≤ N) (hj : 2*j ≤ t) (c : ℂ) :
    ∃ x y z : Harmonic N t, ∀ U V,
      binary U V x y z = C c * (U^(t/2-j) * V^j) := by
  obtain ⟨x,y,z,h⟩ := pin_scalar hN hj c
  refine ⟨x,y,z,fun U V => ?_⟩
  unfold binary
  rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · simp [h]
  · intro a _ ha
    simp [h,ha]

theorem local_expansion {D : ℕ} (p : P1) (f : ℂ[X]) (hf : f.natDegree ≤ D) :
    ∃ a : ℕ → ℂ, ∑ i ∈ range (D+1), C (a i) * (localU p^(D-i) * localV p^i) = f := by
  cases p with
  | some z =>
    refine ⟨(taylor (-z) f).coeff,?_⟩
    have h : (taylor (-z) f).natDegree < D+1 := by rw [natDegree_taylor]; omega
    have he := congrArg (taylor z) ((taylor (-z) f).as_sum_range_C_mul_X_pow' h)
    simpa only [taylor_taylor,neg_add_cancel,add_neg_cancel,taylor_zero,map_sum,
      taylor_mul,taylor_C,taylor_X_pow,localU,localV,one_pow,one_mul] using he.symm
  | none =>
    refine ⟨fun i => f.coeff (D-i),?_⟩
    simp only [localU,localV,one_pow,mul_one]
    refine Eq.trans ?_ (f.as_sum_range_C_mul_X_pow' (show f.natDegree < D+1 by omega)).symm
    exact Finset.sum_range_reflect (fun i => C (f.coeff i) * X^i) (D+1)

theorem local_pins (hN : 3*t ≤ N) (p : P1) (f : ℂ[X]) (hf : f.natDegree ≤ t/2) :
    ∃ x y z : Fin (t/2+1) → Harmonic N t,
      ∑ i, binary (localU p) (localV p) (x i) (y i) (z i) = f := by
  obtain ⟨a,ha⟩ := local_expansion p f hf
  have h (i : Fin (t/2+1)) := pin_binary hN (j := i.val) (by omega) (a i)
  choose x y z hxyz using h
  refine ⟨x,y,z,?_⟩
  simp_rw [hxyz]
  refine Eq.trans ?_ ha
  exact Fin.sum_univ_eq_sum_range (fun i => C (a i) * (localU p^(t/2-i) * localV p^i)) _

end SpechtRankExponents.Block
