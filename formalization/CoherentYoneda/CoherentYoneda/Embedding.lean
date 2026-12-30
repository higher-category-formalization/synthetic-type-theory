import CoherentYoneda.Change
import CoherentYoneda.Diagram

/-! Curried Yoneda and its induced maps, compared as entire diagrams. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

namespace RSTT.YonedaBridge
open Simplicial.SpaceBridge
open Simplicial.Split Simplicial.Split.Representable
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
open MonoidalClosed

theorem natural (A : SSet.{u}) :
    AreHomotopic (embedding A) (printedYonedaEmbedding A) :=
  curryHom (agreement A)

variable (A : SSet.{u}) [A.Quasicategory]

theorem faithful : SimplicialMap.IsFullyFaithful (embedding A) := by
  let : (U.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : ((ihom (U.obj A.op)).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact changeFF (natural A) (printedYonedaEmbedding_isFullyFaithful A)

theorem onHom (x y : (U.obj A) _⦋0⦌) :
    HasSimplicialHomotopyInverse (HigherToposTheory.rightMappingSpaceMap (embedding A) x y) := by
  let : (U.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : ((ihom (U.obj A.op)).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).mp
    (faithful A) x y

/-- Covariant Yoneda for a complete Segal space. Use the double
opposite as index, keeping HCFP's variance convention throughout. -/
abbrev covariant (X : BisimplicialSet.{u}) := embedding (Pair.Q X).op

theorem covariantFullyFaithful {X : BisimplicialSet.{u}} (hx : IsCompleteSegalSpaceSpec X) :
    SimplicialMap.IsFullyFaithful (covariant X) := by
  let := Pair.opCategory hx
  exact faithful _

end
end RSTT.YonedaBridge
