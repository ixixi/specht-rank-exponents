module

public import SpechtRankExponents.Net
public import SpechtRankExponents.BinaryRank
public import SpechtRankExponents.LimitUniform

/-! One list simultaneously approximates the forms, their jet profiles
and the costs of all apolarity conditions. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation InvariantTensorRank.Tensor Filter Topology Real
namespace SpechtRankExponents.Net
open Block Binary

variable {Ω : Type*} {Φ : Ω → Point} {α ε : ℝ} {m n t : ℕ}
  {c : ℕ → ℂ} {φ ψ : Point}

theorem ne_of_one_le {I : Type} [Fintype I] {X : Array I} (h : 1 ≤ value φ X) :
    X ≠ 0 := by
  intro he
  have hr := h.trans (value_le_rank φ X)
  rw [(rank_zero_iff _).mpr he] at hr
  norm_num at hr

def Dominates (φ ψ : Point) (m : ℕ) (ε : ℝ) : Prop :=
  ∀ N : ℕ, m ≤ N → ∀ X : Array (Fin N → Fin 2), Invariant X → X ≠ 0 →
    logb 2 (value ψ X) / N ≤ logb 2 (value φ X) / N + ε

theorem Dominates.price (h : Dominates φ ψ m ε) (hn : m ≤ n)
    (hc : 1 ≤ ψ.price n t (T n t (t/2) c)) :
    formLog ψ n t c / n ≤ formLog φ n t c / n + ε := by
  have hv : 1 ≤ value ψ (extension n t (t/2) c) := by rw [value_extension]; exact hc
  have hl := h n hn _ (invariant_extension n t (t/2) c) (ne_of_one_le hv)
  rw [value_extension,value_extension] at hl
  exact hl

theorem Dominates.head (h : Dominates φ ψ m ε) (hn : m ≤ n)
    (ht : 3*t ≤ n) (p : P1) {k : ℕ} (hk : k ≤ t/2) :
    headLog ψ n t p k / n ≤ headLog φ n t p k / n + ε := by
  obtain ⟨i,hi,he⟩ := head_realized ψ n t p k
  rw [he]
  have hu := h.price (c := jet (t/2) p i) (t := t) hn (jet_one_le ψ ht p (hi.trans hk))
  exact hu.trans (add_le_add_left
    (div_le_div_of_nonneg_right (jet_head φ ht p hi hk) (Nat.cast_nonneg n)) _)

theorem Dominates.profile (h : Dominates φ ψ m ε) (ha : 0 < α) (ha' : α ≤ 1/3)
    (p : P1) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    envelope ψ α p s ≤ envelope φ α p s + ε := by
  obtain ⟨N,D,hN,hface⟩ := canonical_sizes ha ha'
  apply le_of_tendsto_of_tendsto (hN.canonical_limit ψ p hface hs)
    ((hN.canonical_limit φ p hface hs).add_const ε)
  filter_upwards [hN.large.eventually (eventually_ge_atTop m),hN.valid,
    (hN.floor_cut hs).index] with l hl hv hi
  apply h.head hl hv p
  simpa only [show 2*D l/2 = D l by omega] using hi

theorem cost_compare {b b' : P1 → ℝ → ℝ} {g g' : ℝ} {D : ℕ}
    (hb : JetProfile b g) (hb' : JetProfile b' g') (hD : 0 < D)
    (h : ∀ p s, s ∈ Set.Icc (0:ℝ) 1 → b p s ≤ b' p s + ε) (c : ℕ → ℂ) :
    jetCost b D c ≤ jetCost b' D c + ε := by
  obtain ⟨k,f,hk,hf,ha,hv⟩ := (jetCost_le_iff hb' hD).mp (le_refl (jetCost b' D c))
  refine (jetCost_le_iff hb hD).mpr ⟨k,f,hk,hf,ha,?_⟩
  intro p hp
  exact (h p _ (nat_div_mem_unit hD ((ordAt_le_degree hf ha.2.1 p).trans ha.1))).trans
    (add_le_add_left (hv p hp) _)

theorem profile_net [TopologicalSpace Ω] [CompactSpace Ω] (hc : Pointwise Φ)
    (ha : 0 < α) (ha' : α ≤ 1/3) (hε : 0 < ε) :
    ∃ S : Finset Ω, ∀ y : Ω, ∃ x ∈ S, ∀ p s, s ∈ Set.Icc (0:ℝ) 1 →
      envelope (Φ y) α p s ≤ envelope (Φ x) α p s + ε := by
  obtain ⟨S,m,h⟩ := one_sided hc (Fin 2) hε
  refine ⟨S,fun y => ?_⟩
  obtain ⟨x,hx,hxy⟩ := h y
  exact ⟨x,hx,Dominates.profile hxy ha ha'⟩

end SpechtRankExponents.Net
