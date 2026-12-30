import TwistedHCFP.Family
import RezkExamples.Core

/-! Applications at the split Reedy interpretation and at coherent nerves.
Both universe lifts remain visible in the types of the functors. -/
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
namespace Examples
open RSTT.ClassifyingDiagram
open Simplicial.Split.RezkExamples
open Simplicial.Transfer Simplicial.Transfer.Reedy Simplicial.DirectedUniverse

theorem realized {X : BisimplicialSet.{u}} (r : IsReedyFibrant X) (h : RealizesRezk (reedy r)) :
    SimplicialMap.IsFullyFaithful (TwistedTransfer.covariant X) :=
  covariantFF ((RezkExamples.comparison r).mp h)

theorem classifier : SimplicialMap.IsFullyFaithful
    (TwistedTransfer.covariant (obj Spaces.{u})) :=
  covariantFF Completeness.css

theorem finiteSkeleton :
    SimplicialMap.IsFullyFaithful (TwistedTransfer.covariant (diagram Pointed.Size)) :=
  realized (complete Pointed.Size).1.1 skeleton

theorem finitePointed :
    SimplicialMap.IsFullyFaithful (TwistedTransfer.covariant (diagram Pointed.All)) :=
  realized (complete Pointed.All).1.1 allPointed

theorem groupoidal (K : SSet.{u}) [K.KanComplex] :
    SimplicialMap.IsFullyFaithful (TwistedTransfer.covariant (coherentNerve.obj K)) :=
  covariantFF (coherentNerve_completeSegal_conditions_of_quasicategory K)

theorem spacesHom (x y : (U.obj HigherToposTheory.spaces.{u}) _⦋0⦌) :
    HasSimplicialHomotopyInverse (HigherToposTheory.rightMappingSpaceMap
      (TwistedTransfer.yoneda HigherToposTheory.spaces.{u}) x y) :=
  onHom _ _ _

end Examples

end
end RSTT.TwistedTransfer
