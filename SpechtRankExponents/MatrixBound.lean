module

public import SpechtRankExponents.MatrixSpan
public import SpechtRankExponents.MatrixPrice

/-! The dimension, rather than the order of the permutation group,
bounds the cost of recovering a tensor. -/
@[expose] public section
noncomputable section
open Finset SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents.MatrixTest

variable {I J K W L : Type}
  [Fintype I] [Fintype J] [Fintype K] [Fintype W] [Fintype L]

theorem remove_loss {p q D R : ℝ} {c : ℕ} (hq : 0 ≤ q) (hD : 0 ≤ D)
    (h : ∀ k : ℕ, p^(k+c) ≤ D^(k+c) * (R * q^k)) :
    p ≤ D * q := by
  by_contra! hlt
  have hp := (mul_nonneg hD hq).trans_lt hlt
  have hdq : 0 < D*q := by
    refine (mul_nonneg hD hq).lt_of_ne (fun he => ?_)
    have hz := (pow_pos hp _).trans_le (h 1)
    rw [pow_one,pow_add,pow_one,show D * D ^ c * (R * q) = D ^ c * R * (D*q) by ring,
      ← he,mul_zero] at hz
    exact lt_irrefl _ hz
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (D^c * R / p^c) ((one_lt_div hdq).mpr hlt)
  rw [div_pow,div_lt_div_iff₀ (pow_pos hp _) (pow_pos hdq _),mul_pow] at hk
  have h' := h k
  rw [pow_add,pow_add] at h'
  exact hk.not_ge (h'.trans_eq (by ring))

theorem price_nonneg (X : W → I → J → K → ℂ) (φ : Point) (u : Packet W L) :
    0 ≤ price X φ u := φ.nonneg _

theorem bound (X : W → I → J → K → ℂ) (φ : Point)
    {S : Set (Packet W L)} {u : Packet W L}
    (hne : ∃ z ∈ S, z ≠ 0) (h : ∀ r, Dominated (coord u r) (coordinateSet S))
    {q : ℝ} (hq : 0 ≤ q) (hs : ∀ y ∈ S, price X φ y ≤ q) :
    price X φ u ≤ (Fintype.card W : ℝ)^Fintype.card L * q := by
  obtain ⟨c,hc⟩ := repeated_span hne h
  let n := c * Fintype.card L
  let R := ∑ w : Fin n → W, price X φ (pureWord w)
  have hR : 0 ≤ R := sum_nonneg fun _ _ => price_nonneg _ _ _
  apply remove_loss (R := R) (c := c) hq (by positivity)
  intro k
  obtain ⟨e,he⟩ := hc k
  have hb : ∀ z ∈ orbitSet (candidates S k n), price X φ z ≤ R * q^k := by
    rintro _ ⟨_,⟨w,y,hy,rfl⟩,σ,rfl⟩
    rw [price_reorder,price_cat,price_blocks]
    apply mul_le_mul _ _ (prod_nonneg fun _ _ => price_nonneg _ _ _) hR
    · exact single_le_sum (f := fun v => price X φ (pureWord v))
        (fun _ _ => price_nonneg _ _ _) (mem_univ w)
    · simpa using prod_le_prod₀ (s := univ) (f := fun i => price X φ (y i))
        (g := fun _ => q) (fun _ _ => price_nonneg _ _ _) (fun i _ => hs _ (hy i))
  have hh := price_span X φ (mul_nonneg hR (pow_nonneg hq k)) he hb
  rw [price_reorder,price_blocks,prod_const,card_univ,Fintype.card_fin,
    Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin,
    Nat.mul_comm (k+c),pow_mul] at hh
  exact hh

end SpechtRankExponents.MatrixTest
