module

public import SpechtRankExponents.NetFamily
public import SpechtRankExponents.RationalFlagPoint

/-! Pointwise convergence on the entire additive spectrum. Each rectangular
coordinate has a uniform bound. The ultrafilter proof takes all coordinate
limits along the same filter and checks every law at the limit. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Filter Topology
open scoped Classical
namespace SpechtRankExponents.Net

abbrev Spectrum := {φ : Point // DirectSumAdditive φ}

/-- The coordinates include all shapes, with no nonemptiness assumption. -/
structure Rectangle where
  I : Type
  J : Type
  K : Type
  iI : Fintype I
  iJ : Fintype J
  iK : Fintype K
  entries : I → J → K → ℂ

def evaluations (φ : Spectrum) (r : Rectangle) : ℝ :=
  @Point.val φ.val r.I r.J r.K r.iI r.iJ r.iK r.entries

scoped instance spectrumTopology : TopologicalSpace Spectrum :=
  TopologicalSpace.induced evaluations inferInstance

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem continuous_rectangular (f : I → J → K → ℂ) :
    Continuous fun φ : Spectrum => φ.val.val f :=
  (continuous_apply (⟨I, J, K, inferInstance, inferInstance, inferInstance, f⟩ :
    Rectangle)).comp (show Continuous evaluations from continuous_induced_dom)

theorem classicalPointwise : Pointwise classicalSpectrum :=
  fun X => continuous_rectangular (fun a b c => X ![a,b,c])

theorem rectangular_bound (φ : Point) (f : I → J → K → ℂ) :
    φ.val f ≤ Fintype.card (I × J) := by
  apply (φ.lower f).le
  apply φ.decomposes (fun a : I × J => fun i => if i = a.1 then 1 else 0)
    (fun a j => if j = a.2 then 1 else 0) (fun a k => f a.1 a.2 k)
  intro i j k
  simp [Fintype.sum_prod_type, ite_mul, mul_ite]

variable (U : Ultrafilter Spectrum)

def spectrumLimit (f : I → J → K → ℂ) : ℝ :=
  limUnder (U : Filter Spectrum) fun φ => φ.val.val f

theorem tendsto_spectrumLimit (f : I → J → K → ℂ) :
    Tendsto (fun φ : Spectrum => φ.val.val f) U (𝓝 (spectrumLimit U f)) := by
  apply tendsto_nhds_limUnder
  let g := fun φ : Spectrum => φ.val.val f
  have h : Set.Icc 0 (Fintype.card (I × J) : ℝ) ∈ U.map g :=
    Ultrafilter.mem_map.mpr (Eventually.of_forall fun φ =>
      ⟨φ.val.nonneg f, rectangular_bound φ.val f⟩)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map g) h
  exact ⟨x, hx⟩

/-- All the point axioms are closed under coordinatewise limits. -/
def limitPoint : Point where
  val := spectrumLimit U
  nonneg f := le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_spectrumLimit U f)
    fun φ => φ.val.nonneg f
  zero I J K := tendsto_nhds_unique_of_eventuallyEq (tendsto_spectrumLimit U _)
    tendsto_const_nhds (.of_forall fun φ => φ.val.zero I J K)
  diagonal I := tendsto_nhds_unique_of_eventuallyEq (tendsto_spectrumLimit U _)
    tendsto_const_nhds (.of_forall fun φ => φ.val.diagonal I)
  tensor f g := tendsto_nhds_unique_of_eventuallyEq (tendsto_spectrumLimit U _)
    ((tendsto_spectrumLimit U f).mul (tendsto_spectrumLimit U g))
    (.of_forall fun φ => φ.val.tensor f g)
  add f g := le_of_tendsto_of_tendsto' (tendsto_spectrumLimit U _)
    ((tendsto_spectrumLimit U f).add (tendsto_spectrumLimit U g))
    fun φ => φ.val.add f g
  map f x y z := le_of_tendsto_of_tendsto' (tendsto_spectrumLimit U _)
    (tendsto_spectrumLimit U f) fun φ => φ.val.map f x y z

theorem limitPoint_additive : DirectSumAdditive (limitPoint U) := by
  intro I J K L M N _ _ _ _ _ _ f g
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_spectrumLimit U (blockSum f g))
    ((tendsto_spectrumLimit U f).add (tendsto_spectrumLimit U g))
    (.of_forall fun φ => φ.property f g)

scoped instance classicalCompact : CompactSpace Spectrum where
  isCompact_univ := by
    refine isCompact_iff_ultrafilter_le_nhds.mpr fun U _ =>
      ⟨⟨limitPoint U, limitPoint_additive U⟩, Set.mem_univ _, ?_⟩
    rw [show spectrumTopology = TopologicalSpace.induced evaluations inferInstance from rfl,
      nhds_induced, ← map_le_iff_le_comap]
    apply tendsto_pi_nhds.mpr
    rintro ⟨I, J, K, iI, iJ, iK, f⟩
    exact tendsto_spectrumLimit U f

end SpechtRankExponents.Net
