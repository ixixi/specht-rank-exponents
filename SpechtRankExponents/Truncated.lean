module
public import SpechtRankExponents.HalfDegree
public import SpechtRankExponents.Rising
public import SpechtRankExponents.SpechtJets

/-! The finite obstruction as a necessary and sufficient condition
for membership in a prescribed Taylor span. -/
@[expose] public section
noncomputable section
open Polynomial SpechtRankSeparation
open scoped Classical

namespace SpechtRankExponents

variable {N t D k J : ℕ} {g : ℂ[X]} {L a b : ℂ}

theorem rising_annihilates_iff
    (h : L * rising a (J+1) * rising b J * rising (b-a) J ≠ 0)
    (hg : g ≠ 0) (hk : k ≤ D) (hgk : g.natDegree ≤ k)
    (hn : 2 * (risingRoots L g).card + 1 ≤ D-k) :
    Annihilates D (risingSeq L a b J) k g ↔ J < ordAt k g (some 0) := by
  refine ⟨fun ha => rising_annihilator_order h hg ha hn,
    annihilates_of_tail hg hk hgk ?_⟩
  intro i hi _
  simp [risingSeq,not_le.mpr hi]

theorem rising_mem_spechtJets_iff (hN : 3*t ≤ N)
    (h : L * rising a (J+1) * rising b J * rising (b-a) J ≠ 0)
    (hg : g ≠ 0) (hk : k ≤ t/2) (hgk : g.natDegree ≤ k)
    (hn : 2 * (risingRoots L g).card + 1 ≤ t/2-k) :
    T N t (t/2) (risingSeq L a b J) ∈ Submodule.span ℂ
      (Set.range (spechtJets N t (centers k g) (ordAt k g))) ↔ J < ordAt k g (some 0) :=
  (annihilates_iff_spechtJets hN hk hg hgk).symm.trans (rising_annihilates_iff h hg hk hgk hn)

end SpechtRankExponents
