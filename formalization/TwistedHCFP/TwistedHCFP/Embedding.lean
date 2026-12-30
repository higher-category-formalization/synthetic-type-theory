import TwistedHCFP.Classification
import TwistedHCFP.Recovery

/-! Currying the classified twisted projection. The equivalence of diagrams
is established before either vertex is fixed. -/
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
variable (A : SSet.{u})

/-- Classify the twisted-arrow left fibration, encode and decode its
classifying diagram, then transpose the two-variable result. -/
def yoneda : U.obj A ⟶ (ihom (U.obj A.op)).obj spaces.{u} :=
  curry (TwistedTransfer.hom A)

variable [A.Quasicategory]

theorem natural : AreHomotopic (yoneda A) (printedYonedaEmbedding A) := by
  apply curryHom
  rw [printedYonedaMap_eq_mappingSpaceDiagram]
  exact homAgreement A

theorem fullyFaithful : SimplicialMap.IsFullyFaithful (yoneda A) := by
  let : (U.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : ((ihom (U.obj A.op)).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact changeFF (natural A) (Recovery.fullyFaithful A)

theorem onHom (x y : (U.obj A) _⦋0⦌) :
    HasSimplicialHomotopyInverse (HigherToposTheory.rightMappingSpaceMap (yoneda A) x y) := by
  let : (U.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : ((ihom (U.obj A.op)).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).mp
    (fullyFaithful A) x y

abbrev covariant (X : BisimplicialSet.{u}) := yoneda (Pair.Q X).op

theorem covariantFF {X : BisimplicialSet.{u}} (h : IsCompleteSegalSpaceSpec X) :
    SimplicialMap.IsFullyFaithful (covariant X) := by
  let := Pair.opCategory h
  exact fullyFaithful _

end
end RSTT.TwistedTransfer
