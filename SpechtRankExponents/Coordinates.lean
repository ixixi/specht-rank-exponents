module

public import SpechtRankExponents.SpechtJets
public import SpechtRankExponents.InitialSpan

/-! Initial jet spaces in arbitrary homogeneous coordinates. -/
@[expose] public section
noncomputable section
open Polynomial Finset Module
open scoped Classical

namespace SpechtRankExponents
variable {D k i j : ℕ} {a b c d r s t : ℂ} {p : P1}

/-- The base vector (a,b) represents p, the direction (c,d) is independent. -/
def IsFrame (p : P1) (a b c d : ℂ) : Prop :=
  (match p with | some z => b = z * a | none => a = 0) ∧ a*d-b*c ≠ 0

/-- The linear polynomial with constant term a and slope b. -/
def affineLine (a b : ℂ) : ℂ[X] := C a + C b * X

/-- Local chart relative to the standard representative and tangent vector. -/
def framePair (p : P1) (U W : ℂ[X]) : ℂ[X] × ℂ[X] :=
  match p with
  | some z => (U, W + C z * U)
  | none => (W,U)

theorem IsFrame.parameters (h : IsFrame p a b c d) :
    ∃ r s t : ℂ, r ≠ 0 ∧ t ≠ 0 ∧
      (affineLine a c, affineLine b d) = framePair p (affineLine r s) (C t * X) := by
  rcases h with ⟨he,hn⟩
  cases p with
  | none =>
    change a = 0 at he
    subst a
    simp only [zero_mul,zero_sub,neg_ne_zero,mul_ne_zero_iff] at hn
    exact ⟨b,d,c,hn.1,hn.2,by simp [affineLine,framePair]⟩
  | some z =>
    change b = z * a at he
    subst b
    have hn' : a * (d-z*c) ≠ 0 := by convert hn using 2; ring
    refine ⟨a,c,d-z*c,(mul_ne_zero_iff.mp hn').1,(mul_ne_zero_iff.mp hn').2,?_⟩
    simp only [framePair,affineLine,Prod.mk.injEq,true_and,map_sub,map_mul]
    ring

theorem jet_finite_eq (D i j : ℕ) (z : ℂ) :
    jet D (some z) i j = (j.choose i : ℂ) * z^(j-i) := by
  rw [jet,taylor_coeff,X_pow_eq_monomial,hasseDeriv_monomial,eval_monomial,mul_one]

/-- Expansion of a binary monomial in the two coordinates of the standard frame. -/
theorem framePair_expand (p : P1) (U W : ℂ[X]) (hj : j ≤ D) :
    (framePair p U W).1^(D-j) * (framePair p U W).2^j =
      ∑ l ∈ range (D+1), C (jet D p l j) * (U^(D-l) * W^l) := by
  cases p with
  | none =>
    rw [sum_eq_single (D-j)]
    · simp [framePair,jet,Nat.sub_add_cancel hj,Nat.sub_sub_self hj,mul_comm]
    · intro l _ hl
      simp [jet,show l+j ≠ D by omega]
    · simp [mem_range,show D-j < D+1 by omega]
  | some z =>
    change U^(D-j) * (W+C z * U)^j = _
    rw [add_pow,Finset.mul_sum]
    refine Eq.trans ?_ (sum_subset (range_mono (Nat.succ_le_succ hj)) ?_)
    · apply sum_congr rfl
      intro l hl
      rw [mem_range] at hl
      rw [jet_finite_eq,map_mul,map_pow,map_natCast,mul_pow,show D-l = (D-j)+(j-l) by omega,pow_add]
      ring
    · intro l _ hl
      rw [mem_range] at hl
      simp [jet_finite_eq,Nat.choose_eq_zero_of_lt (show j < l by omega)]

/-- Row i and column j of the coefficient change. -/
def frameEntry (D : ℕ) (r s t : ℂ) (i j : ℕ) : ℂ :=
  ((affineLine r s)^(D-j) * (C t * X)^j).coeff i

theorem frameEntry_above (D : ℕ) (r s t : ℂ) (h : i < j) :
    frameEntry D r s t i j = 0 := by
  rw [frameEntry,mul_pow,← mul_assoc,coeff_mul_X_pow',ite_eq_right (by omega)]

theorem frameEntry_diag (D i : ℕ) (r s t : ℂ) :
    frameEntry D r s t i i = r^(D-i) * t^i := by
  rw [frameEntry,mul_pow,← mul_assoc,coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,
    coeff_zero_eq_eval_zero]
  simp [affineLine]

def frameJet (D : ℕ) (a b c d : ℂ) (i j : ℕ) : ℂ :=
  ((affineLine a c)^(D-j) * (affineLine b d)^j).coeff i

theorem frameJet_eq (he : (affineLine a c, affineLine b d) =
    framePair p (affineLine r s) (C t * X)) (hi : i ≤ D) (hj : j ≤ D) :
    frameJet D a b c d i j =
      ∑ l ∈ range (i+1), frameEntry D r s t i l * jet D p l j := by
  have hx := framePair_expand p (affineLine r s) (C t * X) hj
  rw [← he] at hx
  rw [frameJet,hx,finsetSum_coeff]
  simp only [coeff_C_mul]
  symm
  refine Eq.trans (sum_subset (range_mono (Nat.succ_le_succ hi)) ?_) ?_
  · intro l _ hl
    rw [mem_range] at hl
    rw [frameEntry_above _ _ _ _ (by omega),zero_mul]
  · exact sum_congr rfl (fun l _ => mul_comm _ _)

def frameMap (D : ℕ) (a b c d : ℂ) (i : ℕ) : Dual ℂ (Form D) :=
  functional D (frameJet D a b c d i)

theorem frameMap_eq (he : (affineLine a c, affineLine b d) =
    framePair p (affineLine r s) (C t * X)) (hi : i ≤ D) :
    frameMap D a b c d i =
      ∑ l ∈ range (i+1), frameEntry D r s t i l • jetMap D p l := by
  apply (degreeLT.basis ℂ (D+1)).ext
  intro j
  simp only [frameMap,jetMap,LinearMap.sum_apply,LinearMap.smul_apply,
    functional_basis,smul_eq_mul]
  exact frameJet_eq he hi (Nat.lt_succ_iff.mp j.isLt)


/-- The coordinate calculation applies before or after any fixed linear map. -/
theorem IsFrame.initialSpan_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h : IsFrame p a b c d) (hk : k ≤ D)
    (L : Dual ℂ (Form D) →ₗ[ℂ] V) :
    initialSpan (fun i => L (frameMap D a b c d i)) k =
      initialSpan (fun i => L (jetMap D p i)) k := by
  obtain ⟨u,v,w,hu,hw,he⟩ := h.parameters
  apply initialSpan_triangular (frameEntry D u v w)
  · intro i _
    rw [frameEntry_diag]
    exact mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hw)
  · intro i hi
    rw [frameMap_eq he (hi.trans hk),map_sum]
    simp only [map_smul]

open SpechtRankSeparation

theorem IsFrame.specht_span_eq {N n : ℕ} (h : IsFrame p a b c d) (hk : k ≤ n/2) :
    initialSpan (fun i => T N n (n/2) (frameJet (n/2) a b c d i)) k =
      initialSpan (fun i => T N n (n/2) (jet (n/2) p i)) k := by
  simpa only [frameMap,jetMap,toSpecht_functional] using h.initialSpan_eq hk (toSpecht N n)

end SpechtRankExponents
