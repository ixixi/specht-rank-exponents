module
public import SpechtRankExponents.EndpointBound
public import SpechtRankExponents.EndpointZero
public import SpechtRankExponents.FixedEndpoint

/-! The initial exponent for arbitrary stable sequences, with uniform
control in the centre and the truncation order. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Filter Topology Real
namespace SpechtRankExponents.Block

theorem point_limit (φ : Point) (α : ℝ) (p : P1) : PointLimit φ α p := by
  intro s N t K h
  rcases h.range.1.eq_or_lt with hs|hs
  · subst s
    by_cases hp : p = some 0
    · subst p
      exact h.origin φ
    apply h.endpoint φ p
    filter_upwards [h.valid,h.index] with l hv hi using endpoint_bound φ hv hp hi
  · exact h.positive φ p hs

theorem jet_profile (φ : Point) {α : ℝ} (ha : 0 < α) (ha' : α ≤ 1/3) :
    JetProfile (envelope φ α) (envelope φ α none 1) :=
  profile ha ha' (point_limit φ α)

theorem Sizes.grid (φ : Point) {α ε : ℝ} {N t : ℕ → ℕ}
    (h : Sizes α N t) (he : 0 < ε) :
    ∀ᶠ l in atTop, GridApprox φ (envelope φ α) (N l) (t l) ε :=
  h.uniform (point_limit φ α) he

end SpechtRankExponents.Block
