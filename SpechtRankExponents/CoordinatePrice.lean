module

public import SpechtRankExponents.Coordinates
public import SpechtRankSeparation.SpectralBasis

/-! Initial prices on the harmonic space, including the full-length comparison. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Module Finset
open scoped Classical

namespace SpechtRankExponents
variable {N n k : ℕ} {p : P1} {a b c d : ℂ}

def harmonicJet (N n : ℕ) (p : P1) (i : ℕ) : CForm N n :=
  T N n (n/2) (jet (n/2) p i)

def framedJet (N n : ℕ) (a b c d : ℂ) (i : ℕ) : CForm N n :=
  T N n (n/2) (frameJet (n/2) a b c d i)

theorem harmonic_price_zero (φ : Point) (N n : ℕ) : φ.price N n 0 = 0 :=
  φ.zero _ _ _

theorem harmonic_price_add (φ : Point) (f g : CForm N n) :
    φ.price N n (f+g) ≤ φ.price N n f + φ.price N n g := by
  let B := finBasis ℂ (Harmonic N n)
  exact φ.add (fun i j k => f (B i) (B j) (B k)) (fun i j k => g (B i) (B j) (B k))

theorem harmonic_price_smul (φ : Point) (u : ℂ) (f : CForm N n) :
    φ.price N n (u • f) ≤ φ.price N n f := by
  let B := finBasis ℂ (Harmonic N n)
  exact φ.scale (fun i j k => f (B i) (B j) (B k)) u

theorem harmonic_price_compare (φ : Point) {x y : ℕ → CForm N n}
    (hle : initialSpan x k ≤ initialSpan y k) :
    initialPrice (φ.price N n) x k ≤ (k+1 : ℕ) * initialPrice (φ.price N n) y k :=
  initialPrice_compare _ (harmonic_price_zero φ N n) (harmonic_price_add φ)
    (harmonic_price_smul φ) hle

theorem IsFrame.price_compare (h : IsFrame p a b c d) {a' b' c' d' : ℂ}
    (h' : IsFrame p a' b' c' d') (φ : Point) (N : ℕ) (hk : k ≤ n/2) :
    initialPrice (φ.price N n) (framedJet N n a b c d) k ≤
      (k+1 : ℕ) * initialPrice (φ.price N n) (framedJet N n a' b' c' d') k :=
  harmonic_price_compare φ ((h.specht_span_eq (N := N) hk).trans (h'.specht_span_eq hk).symm).le

theorem IsFrame.standard_price (h : IsFrame p a b c d) (φ : Point) (N : ℕ) (hk : k ≤ n/2) :
    initialPrice (φ.price N n) (framedJet N n a b c d) k ≤
      (k+1 : ℕ) * initialPrice (φ.price N n) (harmonicJet N n p) k ∧
    initialPrice (φ.price N n) (harmonicJet N n p) k ≤
      (k+1 : ℕ) * initialPrice (φ.price N n) (framedJet N n a b c d) k :=
  ⟨harmonic_price_compare φ (h.specht_span_eq hk).le,
    harmonic_price_compare φ (h.specht_span_eq hk).ge⟩

theorem harmonicJet_full (N n : ℕ) (p : P1) (x : ℕ → ℂ) :
    T N n (n/2) x ∈ initialSpan (harmonicJet N n p) (n/2) := by
  have ht := spechtJets_span (S := {p}) (l := fun _ => n/2+1) (t := n) N x (by simp)
  refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ
    (Set.range (spechtJets N n {p} (fun _ => n/2+1))) ≤ _) ht
  rintro z ⟨⟨⟨q,hq⟩,i⟩,rfl⟩
  obtain rfl := mem_singleton.mp hq
  exact mem_initialSpan (harmonicJet N n q) (Nat.lt_succ_iff.mp i.isLt)

theorem harmonicJet_full_price (φ : Point) (N n : ℕ) (p q : P1) :
    initialPrice (φ.price N n) (harmonicJet N n p) (n/2) ≤
      (n/2+1 : ℕ) * initialPrice (φ.price N n) (harmonicJet N n q) (n/2) := by
  apply harmonic_price_compare
  exact initialSpan_le_iff.mpr (fun i _ => harmonicJet_full N n q (jet (n/2) p i))

end SpechtRankExponents
