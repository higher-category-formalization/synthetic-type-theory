import DiagramTransport.Sections
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.PushoutProduct

/-! Restriction to the zero row, relative to a simplicial parameter. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.Simplicial.DiagramTransport
open SpaceBridge Transfer Transfer.Reedy DirectedUniverse
open Transfer.Double Families Split
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
open scoped LeanFormalizations.CompleteSegalSpaces
open CartesianMonoidalCategory
variable {P E X : BisimplicialSet.{u}} {p : E ⟶ X} {K L : SSet.{u}}

abbrev discrete := verticallyDiscrete.{u}
abbrev ε (P : BisimplicialSet.{u}) := verticallyDiscreteAdjRowZero.counit.app P

/-- Test the product of the counit with a parameter inclusion column by
column. -/
private theorem testPushout {A B : BisimplicialSet.{u}} {j : A ⟶ B} [Mono j] (hr : IsReedyFibrant P)
    (s : (curriedTensor BisimplicialSet).PushoutObjObj (ε P) j) (n : ℕ) :
    SSet.categoricalAnodyneExtensions ((horizontalColumnFunctor n).map s.ι) := by
  let C := horizontalColumnFunctor.{u} n
  let t : (curriedTensor SSet).PushoutObjObj (C.map (ε P)) (C.map j) := {
    pt := C.obj s.pt
    inl := C.map s.inl
    inr := C.map s.inr
    isPushout := C.map_isPushout s.isPushout
    ι := C.map s.ι
    inl_ι := (C.map_comp _ _).symm.trans (congrArg C.map s.inl_ι)
    inr_ι := (C.map_comp _ _).symm.trans (congrArg C.map s.inr_ι) }
  have h := categoricalAnodyneExtensions_horizontalColumn_verticallyDiscreteCounit hr n
  have : Mono (C.map (ε P)) := h.1
  have : Mono (C.map j) := by dsimp only [C]; infer_instance
  exact SSet.categoricalAnodyneExtensions_pushoutObjObjι t (.inl h.2)

theorem counitBox {A B : BisimplicialSet.{u}} {j : A ⟶ B} [Mono j]
    (hr : IsReedyFibrant P) (hp : IsReedyLeftFibration p) (hx : IsSegalSpace X)
    (s : (curriedTensor BisimplicialSet).PushoutObjObj (ε P) j) :
    HasLiftingProperty s.ι p := by
  let C := (CategoryTheory.Functor.flipping (C := SimplexCategoryᵒᵖ) (D := SimplexCategoryᵒᵖ)
    (E := Type u)).functor
  apply (C.hasLiftingProperty_iff_of_isEquivalence _ _).mp
  apply hasLiftingProperty_of_categoricalAnodyneExtensions_relativeMatching
  · exact testPushout hr s
  intro n
  exact (SSet.categoricalFibrations.arrow_mk_iso_iff
    (relativeHorizontalRestrictionBoundaryArrowIso (C.map p) n)).mp
      (columnFib hp hx (SSet.boundary n).ι)

end
end RSTT.Simplicial.DiagramTransport
