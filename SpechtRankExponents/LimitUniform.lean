module
public import SpechtRankExponents.LimitOffGrid
public import SpechtRankExponents.FixedPrice

/-! The pointwise-to-uniform step. The topology of the set of centres
plays no part in the argument. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Filter Topology Real Finset
open scoped Classical
namespace SpechtRankExponents.Block

variable {α s ε : ℝ} {N t K : ℕ → ℕ} {φ : Point} {p : P1}

def PointLimit (φ : Point) (α : ℝ) (p : P1) : Prop :=
  ∀ ⦃s : ℝ⦄ ⦃N t K : ℕ → ℕ⦄, Cut α s N t K →
    Tendsto (fun l => headLog φ (N l) (t l) p (K l) / N l)
      atTop (𝓝 (envelope φ α p s))

theorem near_diagonal {u v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 s))
    (hu : ∀ l, dist (u l) (v l) < 1/((l:ℝ)+1)) :
    Tendsto u atTop (𝓝 s) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hz : Tendsto (fun l : ℕ => 1/((l:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hz.eventually_lt_const (half_pos hδ),Metric.tendsto_nhds.mp hv _ (half_pos hδ)]
    with l hl hm
  exact (dist_triangle _ (v l) _).trans_lt (by linarith [hu l])

theorem PointLimit.continuous (hp : PointLimit φ α p) (ha : 0 < α) (ha' : α ≤ 1/3) :
    ContinuousOn (envelope φ α p) (Set.Icc 0 1) := by
  obtain ⟨N,D,h,_⟩ := canonical_sizes ha ha'
  let T : ℕ → ℕ := fun l => 2*D l
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt]
  intro s
  apply tendsto_iff_seq_tendsto.mpr
  intro v hv
  have hv' := tendsto_subtype_rng.mp hv
  have haux (l : ℕ) : ∃ j k : ℕ, l ≤ j ∧ k ≤ T j/2 ∧
      dist ((k:ℝ)/(T j/2:ℕ)) (v l).val < 1/((l:ℝ)+1) ∧
      dist (headLog φ (N j) (T j) p k / N j) (envelope φ α p (v l).val) < 1/((l:ℝ)+1) := by
    have hc := h.floor_cut (v l).property
    have he : (0:ℝ) < 1/((l:ℝ)+1) := by positivity
    obtain ⟨j,hj,hk,hr,hv⟩ := ((eventually_ge_atTop l).and (hc.index.and
      ((Metric.tendsto_nhds.mp hc.order _ he).and (Metric.tendsto_nhds.mp (hp hc) _ he)))).exists
    exact ⟨j,_,hj,hk,hr,hv⟩
  choose J K hJ hK hr hg using haux
  have hj : Tendsto J atTop atTop := tendsto_atTop_mono hJ tendsto_id
  have hc : Cut α s.val (N ∘ J) (T ∘ J) K :=
    ⟨h.subseq hj,s.property,Eventually.of_forall hK,near_diagonal hv' hr⟩
  exact near_diagonal (hp hc) (fun l => (dist_comm _ _).trans_lt (hg l))

theorem PointLimit.uniform (hp : PointLimit φ α p) (h : Sizes α N t)
    (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ k ≤ t l/2, |headLog φ (N l) (t l) p k / N l -
      envelope φ α p ((k:ℝ)/(t l/2:ℕ))| < ε := by
  by_contra hbad
  have hb := frequently_iff_seq_forall.mp (not_eventually.mp hbad)
  obtain ⟨J,hJ,hjk⟩ := hb
  push Not at hjk
  choose K hK hfail using hjk
  let f := frac (t ∘ J) K
  have hf : ∀ᶠ l in atTop, f l ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [hJ.eventually h.half_pos] with l hl using nat_div_mem_unit hl (hK l)
  obtain ⟨s,hs,Q,hQ,hlim⟩ := isCompact_Icc.tendsto_subseq' hf.frequently
  have hq := hQ.tendsto_atTop
  have hc : Cut α s (N ∘ J ∘ Q) (t ∘ J ∘ Q) (K ∘ Q) :=
    ⟨h.subseq (hJ.comp hq),hs,Eventually.of_forall (fun l => hK (Q l)),hlim⟩
  have hd := (hp.continuous h.pos h.stable s hs).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hlim,hq.eventually hf⟩)
  have ht := (hp hc).dist hd
  rw [dist_self] at ht
  obtain ⟨l,hl⟩ := (ht.eventually_lt_const he).exists
  rw [Real.dist_eq] at hl
  exact (hfail (Q l)).not_gt hl

theorem profile (ha : 0 < α) (ha' : α ≤ 1/3) (h : ∀ p, PointLimit φ α p) :
    JetProfile (envelope φ α) (envelope φ α none 1) :=
  ⟨fun p => (h p).continuous ha ha', envelope_mono φ ha ha',
    fun p => envelope_top φ ha ha' p none, fun _ => finite_low_eval φ α none⟩

theorem Sizes.uniform (h : Sizes α N t) (hp : ∀ p, PointLimit φ α p) (he : 0 < ε) :
    ∀ᶠ l in atTop, GridApprox φ (envelope φ α) (N l) (t l) ε := by
  let g := envelope φ α none 1
  obtain ⟨S,hS⟩ := h.eval_off_low φ none (a := g-ε/2) (by unfold g; linarith)
  have hb := profile h.pos h.stable hp
  have hu := h.upper_all φ none (hp none h.full_cut) (a := g+ε/2) (by unfold g; linarith)
  have hall : ∀ᶠ l in atTop, ∀ p ∈ S, ∀ k ≤ t l/2, |headLog φ (N l) (t l) p k / N l -
      envelope φ α p ((k:ℝ)/(t l/2:ℕ))| < ε :=
    (eventually_all_finset S).mpr (fun p _ => (hp p).uniform h he)
  filter_upwards [hS,hu,hall,h.valid,h.half_pos] with l hl hu' hall' hv hd p k hk
  by_cases hs : p ∈ S
  · exact hall' p hs k hk
  obtain ⟨hl',hl''⟩ := hl p hs
  have hlow := hl'.trans_le (div_le_div_of_nonneg_right
    (jet_head φ hv p (Nat.zero_le _) hk) (Nat.cast_nonneg (N l)))
  have hhigh := hu' p k hk
  have hmem := nat_div_mem_unit hd hk
  have hb₀ := hl''.trans_le (hb.mono p ⟨le_rfl,zero_le_one⟩ hmem hmem.1)
  have hb₁ := (hb.mono p hmem ⟨zero_le_one,le_rfl⟩ hmem.2).trans_eq (hb.top p)
  apply abs_lt.mpr
  unfold g at *
  constructor <;> linarith

end SpechtRankExponents.Block
