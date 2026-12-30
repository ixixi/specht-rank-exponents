module
public import SpechtRankExponents.BlockPrices

/-! A monomial measurement of the coefficient functional as one restriction. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Finset Polynomial Module
open scoped Classical

namespace SpechtRankExponents.Block

variable {N t m n d r s q : ℕ}

theorem binary_pair (c : ℕ → ℂ) (x y z : Harmonic N t) :
    pair c (binary 1 X x y z) = T N t (t/2) c x y z := by
  unfold binary T
  rw [pair_sum]
  simp only [one_pow, one_mul, pair_C_mul, pair_X_pow]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem monomial_price (φ : Point) (hN : N = m*n+r) (ht : t = m*(2*d)+s)
    (hr : 3*s ≤ r) (hq : q ≤ s/2) (c : ℕ → ℂ) :
    φ.val (monomialTest (jetArray n d (some 0)) m c q) ≤
      φ.price N t (T N t (t/2) c) := by
  obtain ⟨B,hB⟩ := repeated hN ht
  obtain ⟨u,v,w,hu⟩ := pin_binary hr (j := q) (by omega) 1
  let E := finBasis ℂ (Harmonic n (2*d))
  let L (x : Fin m → Index n (2*d)) := B (E ∘ x) u
  let M (y : Fin m → Index n (2*d)) := B (E ∘ y) v
  let R (z : Fin m → Index n (2*d)) := B (E ∘ z) w
  have hx : monomialTest (jetArray n d (some 0)) m c q =
      fun x y z => T N t (t/2) c (L x) (M y) (R z) := by
    funext x y z
    unfold L M R
    rw [← binary_pair,hB,hu,map_one,one_pow,one_mul,one_mul]
    have ha (x y z : Harmonic n (2*d)) :
        binary 1 X x y z = ∑ i : Fin (d+1), C (harmonicJet n (2*d) (some 0) i x y z) * X^i.val := by
      simpa only [localU,localV,map_zero,add_zero,harmonicJet] using local_series (some 0) x y z
    simp_rw [ha]
    rw [Fintype.prod_sum, sum_mul, pair_sum]
    apply sum_congr rfl
    intro b _
    rw [prod_mul_distrib, ← map_prod,prod_pow_eq_pow_sum,mul_assoc,← pow_add,
      pair_C_mul, pair_X_pow, mul_comm]
    rfl
  rw [hx]
  exact φ.price_upper L M R

end SpechtRankExponents.Block
