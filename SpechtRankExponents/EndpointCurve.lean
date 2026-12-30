module
public import SpechtRankExponents.EndpointDelete

/-! Coefficients under the substitution (u,v) = ((q+z)^2,w).
The parity factor is retained in odd degree. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation SpechtRankSeparation.Split Finset Polynomial Module
open scoped Classical
namespace SpechtRankExponents.Block

variable {N t j : ℕ} {q w : ℂ}

def curveJet (N t : ℕ) (q w : ℂ) (j : ℕ) : CForm N t :=
  T N t (t/2) (fun i => jet t (some q) j (t-2*i) * w^i)

def curveValue (N t : ℕ) (q w : ℂ) : CForm N t :=
  T N t (t/2) (fun i => q^(t-2*i)*w^i)

theorem curveJet_polynomial (q w : ℂ) (j : ℕ) (x y z : Harmonic N t) :
    curveJet N t q w j x y z =
    ((X+C q)^(t%2) * binary ((X+C q)^2) (C w) x y z).coeff j := by
  rw [curveJet,T,binary,mul_sum,finsetSum_coeff]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [jet,taylor_X_pow,← pow_mul,← map_pow]
  have he : t-2*i=t%2+2*(t/2-i) := by omega
  rw [he,pow_add]
  conv_rhs =>
    rw [show (X+C q)^(t%2) * (C (F N t i x y z) * ((X+C q)^(2*(t/2-i))*C (w^i))) =
      C (F N t i x y z) * (C (w^i) * ((X+C q)^(t%2)*(X+C q)^(2*(t/2-i)))) by ring]
  rw [coeff_C_mul,coeff_C_mul]
  ring

theorem curveJet_delete (q w : ℂ) (j : ℕ) (x y z : Harmonic N t) :
    curveJet N t q w j x y z =
      ∑ S : Marks N j, curveValue N (t-j) q w (delete S x) (delete S y) (delete S z) := by
  unfold curveJet curveValue T
  rw [sum_comm (s := (univ : Finset (Marks N j)))]
  simp_rw [← mul_sum, marked_F]
  refine Eq.trans (sum_subset (range_mono (show (t-j)/2+1 ≤ t/2+1 by omega)) ?_).symm ?_
  · intro i hi₀ hi
    rw [mem_range] at hi₀ hi
    simp [jet_finite_eq,Nat.choose_eq_zero_of_lt (show t-2*i < j by omega)]
  · apply sum_congr rfl
    intro i _
    rw [jet_finite_eq,show t-2*i-j = t-j-2*i by omega]
    ring

theorem curveJet_price (φ : Point) (p : P1) (N j : ℕ)
    (he : curveValue N (t-j) q w = harmonicJet N (t-j) p 0) :
    φ.price N t (curveJet N t q w j) ≤
      (N.choose j : ℝ) * φ.price N (t-j) (harmonicJet N (t-j) p 0) := by
  let B := finBasis ℂ (Harmonic N t)
  let G := fun (S : Marks N j) a b c => harmonicJet N (t-j) p 0
    (delete S (B a)) (delete S (B b)) (delete S (B c))
  have hG : φ.price N t (curveJet N t q w j) = φ.val (fun a b c => ∑ S, G S a b c) := by
    unfold Point.price
    simp only [curveJet_delete,he,G,B]
  rw [hG]
  refine (φ.sum_le G).trans ?_
  have hl (S : Marks N j) : φ.val (G S) ≤ φ.price N (t-j) (harmonicJet N (t-j) p 0) :=
    φ.price_upper (delete S ∘ B) (delete S ∘ B) (delete S ∘ B)
  simpa [Marks,card_powersetCard] using sum_le_sum (s := univ) (fun S _ => hl S)

theorem curveValue_finite (N t : ℕ) (w : ℂ) :
    curveValue N t 1 w = harmonicJet N t (some w) 0 := by
  unfold curveValue harmonicJet
  congr 1
  funext i
  simp [jet_finite_eq]

theorem curveValue_infty (N : ℕ) (ht : t%2 = 0) :
    curveValue N t 0 1 = harmonicJet N t none 0 := by
  funext x y z
  unfold curveValue harmonicJet T
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  by_cases he : i = t/2
  · simp [he,jet,show t-2*(t/2)=0 by omega]
  · simp [jet,he,zero_pow (show t-2*i ≠ 0 by omega)]

theorem curveJet_infty (N : ℕ) (i : ℕ) :
    curveJet N t 0 1 (t%2 + 2*i) = harmonicJet N t none i := by
  funext x y z
  unfold curveJet harmonicJet T
  apply sum_congr rfl
  intro a ha
  rw [mem_range] at ha
  simp only [jet_finite_eq]
  by_cases he : i+a=t/2
  · simp [jet,he,show t-2*a=t%2+2*i by omega]
  · rcases lt_or_gt_of_ne he with hl|hl
    · simp [jet,he,zero_pow (show t-2*a-(t%2+2*i) ≠ 0 by omega)]
    · simp [jet,he,Nat.choose_eq_zero_of_lt (show t-2*a<t%2+2*i by omega)]

end SpechtRankExponents.Block
