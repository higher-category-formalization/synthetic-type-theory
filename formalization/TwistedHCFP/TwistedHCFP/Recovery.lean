import HorizontalSections
import GrothAction
import DiagramEndpoint
import CoherentYoneda.Pair.Printed

/-! Recover the induced map of the printed embedding. The identity
evaluation comes from the interpretation of §9. The map into sections
comes from the comparison for arbitrary diagrams of spaces. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.TwistedTransfer
open YonedaBridge
open Simplicial.SpaceBridge Simplicial.Split Simplicial.Split.Representable
open MonoidalClosed
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
namespace Recovery

variable {A : SSet.{u}} [A.Quasicategory] (x y : A _⦋0⦌)

theorem toSections : W (printedYonedaRightMappingToSections x y) :=
  DiagramEndpoint.sections_of_all x y Simplicial.GrothAction.diagram_weak

theorem evaluate : W (printedYonedaRightMappingToSections x y ≫
    printedYonedaSectionIdentityEvaluation x y) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _ (toSections x y)
    (HorizontalSections.identity x y)

theorem induced : W (Printed.induced x y) :=
  simplicialGeometricWeakEquivalences.of_postcomp _ _ (evaluate x y) (DiagramEndpoint.value x y)

theorem fullyFaithful (A : SSet.{u}) [A.Quasicategory] :
    SimplicialMap.IsFullyFaithful (printedYonedaEmbedding A) := by
  let : (U.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : ((ihom (U.obj A.op)).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).mpr
  rintro ⟨x⟩ ⟨y⟩
  let : (Printed.domain x y).KanComplex := HigherToposTheory.rightMappingSpace_kanComplex _ _
  let : (Printed.codomain x y).KanComplex := HigherToposTheory.rightMappingSpace_kanComplex _ _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan (Printed.induced x y)).mp
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mp (induced x y))

end Recovery

end
end RSTT.TwistedTransfer
