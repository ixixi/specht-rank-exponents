module

public import SpechtRankExponents.GrowthDefs
public import SpechtRankExponents.MinimalSelection

/-! A full homogeneous piece of the cofactor ideal forces the common
factor to annihilate the original functional. -/
@[expose] public section
noncomputable section
open Polynomial Finset
open scoped Classical

namespace SpechtRankExponents
variable {ι : Type*} {D m : ℕ} {c : ℕ → ℂ} {J : Finset ι}
  {k : ι → ℕ} {f A : ι → ℂ[X]} {G : ℂ[X]}

theorem annihilates_common_of_generated (hm : m ≤ D) (hG : G.natDegree ≤ m)
    (hf : ∀ i ∈ J, Annihilates D c (k i) (f i))
    (hA : ∀ i ∈ J, m ≤ k i ∧ f i = G * A i)
    (hfull : degreeLE ℂ ↑(D - m : ℕ) ≤ generated J (fun i => k i - m) A (D - m)) :
    Annihilates D c m G := by
  let L := (pairMap c).comp (LinearMap.mul ℂ ℂ[X] G)
  have hker : generated J (fun i => k i - m) A (D - m) ≤ LinearMap.ker L := by
    apply iSup_le
    intro i
    apply iSup_le
    intro hi
    rintro _ ⟨q, hq, rfl⟩
    have hq' := natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp hq)
    change q.natDegree ≤ D - m - (k i - m) at hq'
    obtain ⟨hi', he⟩ := hA i hi
    change pair c (G * (A i * q)) = 0
    rw [← mul_assoc, ← he]
    exact (hf i hi).2.2 _ (by omega)
  refine ⟨hm, hG, ?_⟩
  intro q hq
  exact hker (hfull (mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hq)))

/-- No two distinct monic minimal representatives can both be divisible
by an annihilating form. This also covers a common factor of degree zero. -/
theorem minimal_family_card_of_common (hG : G.Monic) (hga : Annihilates D c m G)
    (s : Finset (ℕ × ℂ[X]))
    (hs : ∀ x ∈ s, x.2.Monic ∧ MinimalAnnihilator D c x.1 x.2 ∧ FormDvd m G x.1 x.2) :
    s.card ≤ 1 := by
  have he (x : ℕ × ℂ[X]) (hx : x ∈ s) : x = (m,G) := by
    obtain ⟨hmon, hmin, hd⟩ := hs x hx
    have hm := le_antisymm hd.1 (le_of_not_gt fun hlt => hmin.2.2 _ _ hlt hga hd)
    rw [hm] at hd
    exact Prod.ext hm.symm (hd.eq_of_monic hG hmon).symm
  exact card_le_one.mpr (fun i hi j hj => (he i hi).trans (he j hj).symm)

end SpechtRankExponents
