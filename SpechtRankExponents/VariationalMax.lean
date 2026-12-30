module

public import SpechtRankExponents.VariationalTransfer

/-! Simultaneous finite maxima and the limiting maximal rank exponent. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation InvariantTensorRank.Tensor Filter Topology Real
namespace SpechtRankExponents.Net
open Binary Block

variable {Ω : Type*} {Φ : Ω → Point} {α ε : ℝ} {N t : ℕ → ℕ}

theorem finite_maxima [TopologicalSpace Ω] [CompactSpace Ω]
    (hc : Pointwise Φ) (hd : Duality Φ)
    (ha : 0 < α) (ha' : α ≤ 1/3)
    (hp : ∀ x, JetProfile (envelope (Φ x) α) (envelope (Φ x) α none 1)) (hε : 0 < ε) :
    ∃ (S : Finset Ω) (hS : S.Nonempty) (m : ℕ),
      (∀ D : ℕ, 0 < D → ∀ c : ℕ → ℂ,
        let f := fun x => jetCost (envelope (Φ x) α) D c
        S.sup' hS f ≤ ⨆ x, f x ∧ (⨆ x, f x) ≤ S.sup' hS f + ε) ∧
      (∀ n k : ℕ, m ≤ n → 3*k ≤ n → ∀ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) →
        let f := fun x => formLog (Φ x) n k c / n
        let z := logb 2 (asymptoticRank (harmonicArray n k (k/2) c)) / n
        S.sup' hS f ≤ z ∧ z ≤ S.sup' hS f + ε) := by
  have := hd.nonempty
  obtain ⟨S,m,hs⟩ := one_sided hc (Fin 2) hε
  obtain ⟨x⟩ := hd.nonempty
  obtain ⟨w,hw,_⟩ := hs x
  refine ⟨S,⟨w,hw⟩,m,?_,?_⟩
  · intro D hD c f
    refine ⟨Finset.sup'_le _ _ (fun y _ => le_ciSup (cost_bdd Φ hp hD c) y),ciSup_le ?_⟩
    intro y
    obtain ⟨u,hu,huy⟩ := hs y
    exact (cost_compare (hp y) (hp u) hD (Dominates.profile huy ha ha') c).trans
      (add_le_add_left (Finset.le_sup' f hu) _)
  intro n k hn hk c hne f z
  refine ⟨Finset.sup'_le _ _ (fun y _ => formLog_le_asymptotic (Φ y) hk hne),?_⟩
  have hm : 1 ≤ value (Φ x) (harmonicArray n k (k/2) c) := form_one_le (Φ x) hk hne
  obtain ⟨y,hy⟩ := hd _ (ne_of_one_le hm)
  obtain ⟨u,hu,huy⟩ := hs y
  unfold z
  rw [← hy,value_harmonicArray]
  exact (Dominates.price huy (c := c) (t := k) hn (form_one_le (Φ y) hk hne)).trans
    (add_le_add_left (Finset.le_sup' f hu) _)

/-- The values for nonzero coefficient vectors at one size. -/
def normalizedValues (n k : ℕ) (r : (ℕ → ℂ) → ℝ) : Set ℝ :=
  {z | ∃ c : ℕ → ℂ, (∃ i ≤ k/2, c i ≠ 0) ∧ z = logb 2 (r c) / n}

theorem values_nonempty (n k : ℕ) (r : (ℕ → ℂ) → ℝ) :
    (normalizedValues n k r).Nonempty :=
  ⟨_,fun _ => 1,⟨0,Nat.zero_le _,one_ne_zero⟩,rfl⟩

theorem integer_maximum (n k : ℕ) (r : (ℕ → ℂ) → ℕ)
    (hr : ∀ c, r c ≤ rank (harmonicArray n k (k/2) c)) :
    let S := normalizedValues n k (fun c => r c)
    IsGreatest S (sSup S) := by
  intro S
  let I := Fin (Module.finrank ℂ (Harmonic n k))
  have hf : S.Finite := by
    apply ((Set.finite_Iic (Fintype.card (Fin 3 → I))).image
      (fun i : ℕ => logb 2 i / n)).subset
    rintro _ ⟨c,_,rfl⟩
    exact ⟨r c,(hr c).trans (rank_le_card _),rfl⟩
  exact Set.Nonempty.isGreatest_csSup (values_nonempty _ _ _) hf

theorem maximum_limit_of_fixed [TopologicalSpace Ω] [CompactSpace Ω]
    (hc : Pointwise Φ) (hd : Duality Φ) (h : Sizes α N t)
    (hp : ∀ x p, PointLimit (Φ x) α p)
    (he : ∀ x, FixedEstimate (Φ x) (envelope (Φ x) α) N t)
    (r : ℕ → (ℕ → ℂ) → ℝ)
    (hr : ∀ᶠ l in atTop, ∀ c : ℕ → ℂ, (∃ i ≤ t l/2, c i ≠ 0) →
      asymptoticRank (harmonicArray (N l) (t l) (t l/2) c) ≤ r l c ∧
        r l c ≤ rank (harmonicArray (N l) (t l) (t l/2) c)) :
    Tendsto (fun l => sSup (normalizedValues (N l) (t l) (r l))) atTop
      (𝓝 (⨆ x : Ω, envelope (Φ x) α none 1)) := by
  have := hd.nonempty
  let z := ⨆ x : Ω, envelope (Φ x) α none 1
  have hb : BddAbove (Set.range (fun x : Ω => envelope (Φ x) α none 1)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (envelope_bounds _ _ _ _).2
  have hp' := fun x => profile h.pos h.stable (hp x)
  have hu (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ l in atTop,
      ∀ a ∈ normalizedValues (N l) (t l) (r l), a ≤ z + δ := by
    filter_upwards [hr,transfer hc hd h hp' he hδ,h.half_pos] with l hl ht hD a ha
    obtain ⟨c,hne,rfl⟩ := ha
    have hc' := (abs_lt.mp (ht c hne _ (hl c hne).1 (hl c hne).2)).2
    have hz : (⨆ x, jetCost (envelope (Φ x) α) (t l/2) c) ≤ z :=
      ciSup_le fun x => (jetCost_le_top (hp' x) hD c).trans (le_ciSup hb x)
    linarith
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨x,hx⟩ := exists_lt_of_lt_ciSup hy
    have hhead := (hp x none h.full_cut).eventually_const_lt hx
    filter_upwards [hhead,hu 1 zero_lt_one,h.valid,hr] with l hl hU hv hr'
    obtain ⟨i,hi,hi'⟩ := head_realized (Φ x) (N l) (t l) none (t l/2)
    let c := jet (t l/2) none i
    have hne : ∃ j ≤ t l/2, c j ≠ 0 := by
      refine ⟨t l/2-i,by omega,?_⟩
      simp [c,jet,Nat.add_sub_of_le hi]
    change y < headLog (Φ x) (N l) (t l) none (t l/2) / N l at hl
    rw [hi'] at hl
    have hh := hl.trans_le (formLog_le_of_asymptotic_le (Φ x) hv hne (hr' c hne).1)
    exact hh.trans_le (le_csSup (s := normalizedValues (N l) (t l) (r l))
      ⟨_,hU⟩ ⟨c,hne,rfl⟩)
  intro y hy
  change z < y at hy
  filter_upwards [hu ((y-z)/2) (by linarith)] with l hl
  exact (csSup_le (values_nonempty _ _ _) hl).trans_lt (by linarith)

end SpechtRankExponents.Net
