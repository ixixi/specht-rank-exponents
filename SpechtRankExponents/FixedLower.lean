module
public import SpechtRankExponents.FixedPrice
public import SpechtRankExponents.FixedContinuity
public import SpechtRankExponents.BlockTest
public import SpechtRankExponents.FiniteInverse

/-! Applying the finite inverse theorem to a stable block with a remainder. -/
@[expose] public section
noncomputable section
open Filter Topology Real Finset SpechtRankSeparation
open scoped Classical
namespace SpechtRankExponents
open Block

variable {φ : Point} {n d N t m r s : ℕ} {ρ ε δ g : ℝ} {b : P1 → ℝ → ℝ}

theorem Block.jet_combination (φ : Point) (n d : ℕ) (p : P1) (i : ℕ) :
    logb 2 (φ.val (∑ j : Fin (d+1), jet d p i j • jetArray n d (some 0) j)) =
      jetLog φ n (2*d) p i := by
  have he (j : Fin (d+1)) : harmonicJet n (2*d) (some 0) j = F n (2*d) j := by
    funext x y z
    simp [harmonicJet, T, jet, Polynomial.coeff_X_pow,
      ite_mul, show j.val ≤ d by omega]
  unfold jetLog Point.price
  congr 2
  funext x y z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,jetArray,he]
  simp only [harmonicJet,T,show 2*d/2=d by omega,← Fin.sum_univ_eq_sum_range]

theorem Block.monomial_log (φ : Point) (hN : N = m*n+r) (ht : t = m*(2*d)+s)
    (hr : 3*s ≤ r) (hv : 3*t ≤ N) {c : ℕ → ℂ} (hc : ∃ i ≤ t/2, c i ≠ 0)
    (q : ℕ) (hq : q ≤ t/2-m*d) :
    logb 2 (φ.val (monomialTest (jetArray n d (some 0)) m c q)) ≤
      formLog φ N t c := by
  let X := monomialTest (jetArray n d (some 0)) m c q
  have he : t = 2*(m*d)+s := by rw [ht]; ring
  rcases (φ.nonneg X).eq_or_lt with hz | hp
  · change logb 2 (φ.val X) ≤ _
    rw [← hz,Real.logb_zero]
    exact (formLog_bounds φ hv hc).1
  exact (logb_le_logb (by norm_num) hp (zero_lt_one.trans_le (form_one_le φ hv hc))).mpr
    (monomial_price φ hN ht hr (by omega) c)

theorem fixed_block_bound (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hd : 0 < d) (hn : 6*d ≤ n) :
    ∃ D₀ : ℕ, ∀ (N t m r s : ℕ), D₀ ≤ t/2 → 0 < t/2 → 0 < m →
      ((m*d:ℕ):ℝ) ≤ (1-ρ)*(t/2:ℕ) →
      N=m*n+r → t=m*(2*d)+s → 3*s ≤ r → 3*t ≤ N →
      ∀ (φ : Point) (c : ℕ → ℂ), (∃ i ≤ t/2, c i ≠ 0) →
      ∃ (k : ℕ) (f : Polynomial ℂ), 0 < k ∧ f ≠ 0 ∧ Annihilates (t/2) c k f ∧
        ∀ p ∈ centers k f, headLog φ n (2*d) p (lastBelow d (t/2) (ordAt k f p)) ≤
          formLog φ N t c / m + ⌊1/ρ⌋₊ * logb 2 (d+1) := by
  obtain ⟨D₀,h⟩ := finite_inverse hρ hρ' hd
  refine ⟨D₀,?_⟩
  intro N t m r s hD hD' hm hm' hN ht hr hv φ c hc
  have hi := h (t/2) hD m hm hm' c hc _ _ _ φ (jetArray n d (some 0))
    (array_independent hn _) _ (monomial_log φ hN ht hr hv hc)
  dsimp only at hi
  simp_rw [jet_combination] at hi
  rcases hi with hall | ⟨k,f,hk,_,hf,hA,_,hsmall⟩
  · obtain ⟨f,hf,hA⟩ := exists_top_annihilator c hD'
    refine ⟨_,f,hD',hf,hA,?_⟩
    intro p hp
    obtain ⟨hlt,_,_,_⟩ := lastBelow_bounds hd ((mem_centers hf).mp hp)
      ((ordAt_le_degree hf hA.2.1 p).trans hA.1)
    obtain ⟨i,hi,he⟩ := head_realized φ n (2*d) p (lastBelow d (t/2) (ordAt (t/2) f p))
    rw [he]
    exact hall p i (hi.trans hlt.le)
  · refine ⟨k,f,hk,hf,hA,?_⟩
    intro p hp
    obtain ⟨_,hlt,_,_⟩ := lastBelow_bounds hd ((mem_centers hf).mp hp)
      ((ordAt_le_degree hf hA.2.1 p).trans hA.1)
    obtain ⟨i,hi,he⟩ := head_realized φ n (2*d) p (lastBelow d (t/2) (ordAt k f p))
    rw [he]
    exact hsmall p hp i ((Nat.mul_le_mul_right _ hi).trans_lt hlt)

/-- Rounding root fractions down costs at most the common modulus of
continuity, in addition to the approximation error on the small grid. -/
theorem GridApprox.cost_lower (hgrid : GridApprox φ b n (2*d) ε)
    (hb : JetProfile b g) (hd : 0 < d) (hδ : 1/(d:ℝ) < δ)
    (hu : ∀ p, ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      |x-y| < δ → |b p x - b p y| < ε)
    {D : ℕ} {c : ℕ → ℂ} {B : ℝ} (hD : 0 < D)
    (h : ∃ (k : ℕ) (f : Polynomial ℂ), 0 < k ∧ f ≠ 0 ∧ Annihilates D c k f ∧
        ∀ p ∈ centers k f, headLog φ n (2*d) p (lastBelow d D (ordAt k f p)) ≤ B) :
    jetCost b D c ≤ B / n + 2 * ε := by
  obtain ⟨k,f,hk,hf,hA,he⟩ := h
  apply (jetCost_le_iff hb hD).mpr
  refine ⟨k,f,hk,hf,hA,?_⟩
  intro p hp
  have hiD := (ordAt_le_degree hf hA.2.1 p).trans hA.1
  obtain ⟨hl,_,hpos,hsmall⟩ := lastBelow_bounds hd ((mem_centers hf).mp hp) hiD
  have hc := hu p _ (nat_div_mem_unit hD hiD) _ (nat_div_mem_unit hd hl.le)
    (by rw [abs_of_pos hpos]; exact hsmall.trans_lt hδ)
  have hv := hgrid p (lastBelow d D (ordAt k f p)) (by omega)
  rw [show 2*d/2 = d by omega] at hv
  linarith [(abs_lt.mp hc).2,(abs_lt.mp hv).1,
    div_le_div_of_nonneg_right (he p hp) (Nat.cast_nonneg n)]

end SpechtRankExponents
