module

public import SpechtRankExponents.JetKernel
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.RingTheory.Polynomial.DegreeLT

/-! The annihilator criterion in the dual space of binary forms. -/
@[expose] public section
noncomputable section
open Polynomial Finset Module
open scoped Classical

namespace SpechtRankExponents

abbrev Form (D : ℕ) := ↥(degreeLT ℂ (D+1))

abbrev Slot (S : Finset P1) (l : P1 → ℕ) := Σ p : S, Fin (l p)

def functional (D : ℕ) (c : ℕ → ℂ) : Dual ℂ (Form D) :=
  (pairMap c).comp (degreeLT ℂ (D+1)).subtype

def jetMap (D : ℕ) (p : P1) (i : ℕ) : Dual ℂ (Form D) := functional D (jet D p i)

def jets (D : ℕ) (S : Finset P1) (l : P1 → ℕ) (a : Slot S l) : Dual ℂ (Form D) :=
  jetMap D a.1 a.2

variable {D k : ℕ} {g : ℂ[X]} {c : ℕ → ℂ} {S : Finset P1} {l : P1 → ℕ}

theorem mem_form {f : ℂ[X]} : f ∈ degreeLT ℂ (D+1) ↔ f.natDegree ≤ D := by
  rw [degreeLT_succ_eq_degreeLE,mem_degreeLE,natDegree_le_iff_degree_le]

theorem functional_apply (D : ℕ) (c : ℕ → ℂ) (f : Form D) : functional D c f = pair c f.val :=
  rfl

theorem functional_basis (c : ℕ → ℂ) (j : Fin (D+1)) :
    functional D c (degreeLT.basis ℂ (D+1) j) = c j := by
  rw [functional_apply,degreeLT.basis_val,pair_X_pow]

theorem slot_card (S : Finset P1) (l : P1 → ℕ) :
    Fintype.card (Slot S l) = ∑ p ∈ S, l p := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact sum_coe_sort _ _

theorem sum_ordAt (hgk : g.natDegree ≤ k) :
    ∑ p ∈ centers k g, ordAt k g p = k := by
  have h : (∑ p ∈ g.roots.toFinset.image some, ordAt k g p) = g.natDegree := by
    rw [sum_image (by intro a _ b _; exact Option.some.inj)]
    simp only [ordAt,← count_roots, Multiset.toFinset_sum_count_eq]
    exact (IsAlgClosed.splits g).natDegree_eq_card_roots.symm
  rw [centers, sum_union (by split <;> simp),h]
  split <;> simp [ordAt] <;> omega

theorem sum_ordAt_le (hg : g ≠ 0) (hgk : g.natDegree ≤ k) (S : Finset P1) :
    ∑ p ∈ S, ordAt k g p ≤ k := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₁ := S)
    (s₂ := centers k g)) (fun _ _ _ => Nat.zero_le _)).trans ?_
  have h : ∑ p ∈ centers k g, ordAt k g p = ∑ p ∈ S ∪ centers k g, ordAt k g p := by
    apply sum_subset subset_union_right
    intro p _ hp
    exact Nat.eq_zero_of_not_pos (mt (mem_centers hg).mpr hp)
  rw [← h, sum_ordAt hgk]

theorem ker_jets (f : Form D) :
    f ∈ ⨅ a, LinearMap.ker (jets D S l a) ↔
      ∀ p ∈ S, ∀ i < l p, pair (jet D p i) f.val = 0 := by
  rw [Submodule.mem_iInf]
  exact ⟨fun h p hp i hi => h ⟨⟨p,hp⟩,⟨i,hi⟩⟩, fun h a => h _ a.1.2 _ a.2.2⟩

theorem ker_root_jets (hk : k ≤ D) (hg : g ≠ 0) (hgk : g.natDegree ≤ k)
    (f : Form D) :
    f ∈ ⨅ a, LinearMap.ker (jets D (centers k g) (ordAt k g) a) ↔
      FormDvd k g D f.val := by
  rw [ker_jets,← jet_kernel hk hg hgk (mem_form.mp f.property)]
  exact ⟨fun h p i hi => h p ((mem_centers hg).mpr (by omega)) i hi, fun h p _ => h p⟩

theorem annihilates_iff_span (hk : k ≤ D) (hg : g ≠ 0) (hgk : g.natDegree ≤ k) :
    Annihilates D c k g ↔
      functional D c ∈ Submodule.span ℂ (Set.range (jets D (centers k g) (ordAt k g))) := by
  constructor
  · intro h
    apply mem_span_of_iInf_ker_le_ker
    intro f hf
    obtain ⟨_,q,hq,hf⟩ := (ker_root_jets hk hg hgk f).mp hf
    rw [LinearMap.mem_ker,functional_apply,hf]
    exact h.2.2 q hq
  · intro h
    refine ⟨hk,hgk,?_⟩
    intro q hq
    let f : Form D := ⟨g*q,mem_form.mpr (natDegree_mul_le.trans (by omega))⟩
    have h0 := (ker_root_jets hk hg hgk f).mpr ⟨hk,q,hq,rfl⟩
    change functional D c f = 0
    obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
    rw [← hu,LinearMap.sum_apply]
    apply sum_eq_zero
    intro a _
    have hv := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp h0 a)
    rw [LinearMap.smul_apply,hv,smul_zero]

theorem ker_jets_eq_bot (hl : D+1 ≤ ∑ p ∈ S, l p) :
    (⨅ a, LinearMap.ker (jets D S l a)) = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  rw [Submodule.mem_bot]
  apply Subtype.ext
  change f.val = 0
  by_contra h
  have hD := mem_form.mp f.property
  have hu := (sum_le_sum (s := S) (f := l) (g := ordAt D f.val)
    (fun p hp => (jet_vanish_iff h hD p (l p)).mp ((ker_jets f).mp hf p hp))).trans
      (sum_ordAt_le h hD S)
  omega

theorem jets_span (hl : D+1 ≤ ∑ p ∈ S, l p) :
    Submodule.span ℂ (Set.range (jets D S l)) = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro v
  apply mem_span_of_iInf_ker_le_ker
  rw [ker_jets_eq_bot hl]
  exact bot_le

theorem jets_independent_full (hl : ∑ p ∈ S, l p = D+1) :
    LinearIndependent ℂ (jets D S l) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · exact (jets_span hl.ge).ge
  · rw [slot_card,hl,Subspace.dual_finrank_eq,
      finrank_eq_card_basis (degreeLT.basis ℂ (D+1)),Fintype.card_fin]

/-- Increase the length at one centre, then restrict an independent family. -/
theorem jets_independent (hl : ∑ p ∈ S, l p ≤ D+1) :
    LinearIndependent ℂ (jets D S l) := by
  by_cases hn : S.Nonempty
  · obtain ⟨q,hq⟩ := hn
    let L : P1 → ℕ := fun p => l p + (if p=q then D+1 - ∑ x ∈ S, l x else 0)
    have he : ∑ p ∈ S, L p = D+1 := by
      simp only [L,sum_add_distrib,sum_ite_eq',hq,↓reduceIte]
      omega
    let f : Slot S l → Slot S L :=
      fun a => ⟨a.1,⟨a.2, lt_of_lt_of_le a.2.isLt (Nat.le_add_right _ _)⟩⟩
    have hi : Function.Injective f := by
      rintro ⟨p,i⟩ ⟨r,j⟩ h
      have hp : p = r := congrArg Sigma.fst h
      subst r
      have hij : i.val = j.val := congrArg (fun a : Slot S L => a.2.val) h
      rw [Fin.ext hij]
    exact (jets_independent_full he).comp f hi
  · apply Fintype.linearIndependent_iff.mpr
    intro u _ a
    exact (hn ⟨a.1,a.1.2⟩).elim

theorem root_jets_independent (hk : k ≤ D+1) (hgk : g.natDegree ≤ k) :
    LinearIndependent ℂ (jets D (centers k g) (ordAt k g)) :=
  jets_independent ((sum_ordAt hgk).le.trans hk)

end SpechtRankExponents
