module

public import SpechtRankExponents.BinaryProjection

/-! Binary-word coordinates for the invariant extension of a harmonic form. -/
@[expose] public section
noncomputable section
open Finset SpechtRankSeparation Module
open scoped Classical

namespace SpechtRankExponents.Binary
variable {N t : ℕ}

def axis (N t : ℕ) (w : Word N) : Harmonic N t :=
  project N t (Pi.single w 1)

theorem resolve_axis (x : Harmonic N t) :
    ∑ w, encode N t x w • axis N t w = x := by
  simp only [axis, ← map_smul, ← map_sum]
  refine Eq.trans ?_ (project_encode x)
  apply congrArg (project N t)
  funext w
  simp [Finset.sum_apply,Pi.single_apply]

theorem axis_rewire (σ : Orbit.Group N) (w : Word N) :
    axis N t (fun i => w (σ i)) = Orbit.action σ (axis N t w) := by
  unfold axis
  rw [← project_rewire]
  apply congrArg (project N t)
  funext u
  have h : (fun i => u (σ.symm i)) = w ↔ u = (fun i => w (σ i)) := by
    constructor
    · intro he
      funext i
      simpa using congrFun he (σ i)
    · rintro rfl
      simp
  change (Pi.single (fun i => w (σ i)) 1 : Word N → ℂ) u =
    (Pi.single w 1 : Word N → ℂ) (fun i => u (σ.symm i))
  simp only [Pi.single_apply,h]

def extension (N t j : ℕ) (c : ℕ → ℂ) : Net.Array (Word N) :=
  fun x => T N t j c (axis N t (x 0)) (axis N t (x 1)) (axis N t (x 2))

theorem invariant_extension (N t j : ℕ) (c : ℕ → ℂ) :
    InvariantTensorRank.Tensor.Invariant (extension N t j c) := by
  intro σ x
  simp only [extension, axis_rewire, T, F_permutation _ (Orbit.permutes σ)]

theorem expand_axis (j : ℕ) (c : ℕ → ℂ) (x y z : Harmonic N t) :
    T N t j c x y z =
      ∑ a, ∑ b, ∑ d, encode N t x a * encode N t y b * encode N t z d *
        T N t j c (axis N t a) (axis N t b) (axis N t d) := by
  have first (u v w : Harmonic N t) :
      T N t j c u v w = ∑ a, encode N t u a * T N t j c v w (axis N t a) := by
    have he := congrArg (firstLeg N t j c) (resolve_axis u)
    rw [map_sum] at he
    have h := congrFun (congrFun he v) w
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    refine h.symm.trans ?_
    apply sum_congr rfl
    intro a _
    change encode N t u a * T N t j c (axis N t a) v w = _
    apply congrArg (encode N t u a * ·)
    unfold T
    apply sum_congr rfl
    intro i _
    rw [F_cyclic i (axis N t a) v w]
  rw [first]
  apply sum_congr rfl
  intro a _
  rw [first,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [first,mul_sum,mul_sum]
  simp only [mul_assoc]

theorem value_extension (φ : Point) (N t j : ℕ) (c : ℕ → ℂ) :
    Net.value φ (extension N t j c) = φ.price N t (T N t j c) := by
  refine le_antisymm (φ.price_upper (axis N t) (axis N t) (axis N t)) ?_
  let B := finBasis ℂ (Harmonic N t)
  have h := φ.map (fun a b d => T N t j c (axis N t a) (axis N t b) (axis N t d))
    (fun l a => encode N t (B l) a) (fun m b => encode N t (B m) b)
    (fun p d => encode N t (B p) d)
  simp only [← expand_axis] at h
  exact h

end SpechtRankExponents.Binary
