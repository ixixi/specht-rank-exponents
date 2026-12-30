module
public import SpechtRankExponents.BlockRepeat

/-! The carry in the degree for an arbitrary finite list of blocks. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation SpechtRankSeparation.Pools SpechtRankSeparation.Split
open Finset Polynomial
namespace SpechtRankExponents.Block

theorem parity_carry (r s : ℕ) :
    (r+s)/2-(r/2+s/2) = (r%2)*(s%2) := by
  rcases Nat.mod_two_eq_zero_or_one r with h|h <;> rw [h] <;> omega

theorem binary_pair_join {N n m t r s : ℕ} (e : Fin N ≃ Fin n ⊕ Fin m) (ht : t = r+s)
    (U V : ℂ[X]) (x y z : Harmonic n r) (u v w : Harmonic m s) :
    binary U V (join e ht x u) (join e ht y v) (join e ht z w) =
      U^((r%2)*(s%2)) * (binary U V x y z * binary U V u v w) := by
  rw [binary_join,← parity_carry]
  congr 3
  omega

theorem many_blocks {m : ℕ} (n t : Fin m → ℕ) :
    ∃ B : ((i : Fin m) → Harmonic (n i) (t i)) → Harmonic (∑ i, n i) (∑ i, t i),
      ∀ U V x y z, binary U V (B x) (B y) (B z) =
        U^((∑ i, t i)/2-∑ i, t i/2) * ∏ i, binary U V (x i) (y i) (z i) := by
  induction m with
  | zero =>
    have he : ∑ i, t i = 0 := by simp
    let B : Harmonic (∑ i, n i) (∑ i, t i) := he.symm ▸ vac (∑ i, n i)
    refine ⟨fun _ => B,?_⟩
    intro U V x y z
    have h : ∀ (r : ℕ) (hr : r = 0),
        binary U V (hr.symm ▸ vac (∑ i, n i) : Harmonic (∑ i, n i) r)
          (hr.symm ▸ vac (∑ i, n i)) (hr.symm ▸ vac (∑ i, n i)) = 1 := by
      rintro r rfl
      simp [binary,F,vac]
    rw [show binary U V B B B = 1 from h _ he]
    simp
  | succ m ih =>
    let n' := fun i : Fin m => n i.succ
    let t' := fun i : Fin m => t i.succ
    obtain ⟨B,hB⟩ := ih n' t'
    let e := (finCongr (Fin.sum_univ_succ n)).trans finSumFinEquiv.symm
    have ht : ∑ i, t i = t 0+∑ i, t' i := Fin.sum_univ_succ t
    refine ⟨fun x => join e ht (x 0) (B (fun i => x i.succ)),?_⟩
    intro U V x y z
    rw [binary_join,hB,Fin.prod_univ_succ,Fin.sum_univ_succ (fun i => t i / 2)]
    have hl : (∑ i, t' i/2) * 2 ≤ ∑ i, t' i := by
      rw [sum_mul]
      exact sum_le_sum (fun i _ => by omega)
    rw [show ((∑ i, t i)/2 - (t 0/2 + ∑ i : Fin m, t i.succ/2)) =
      ((∑ i, t i)/2 - (t 0/2+(∑ i, t' i)/2)) + ((∑ i, t' i)/2 - ∑ i, t' i/2) by
        change (∑ i, t i)/2 - (t 0/2 + ∑ i, t' i/2) = _
        omega,pow_add]
    ring

end SpechtRankExponents.Block
