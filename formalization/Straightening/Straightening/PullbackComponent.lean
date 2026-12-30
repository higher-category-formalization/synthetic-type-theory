import Straightening.SharpPullback
import Straightening.DiagramPullback
import HigherToposTheory.Chapter3.UniversalRightFibrationAmbient

/-! # Components of the base change isomorphism -/

open CategoryTheory HigherToposTheory
noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening
open Enriched
attribute [local instance] MarkedSimplicialPresheafDiagram.sharpDiagramOrdinaryEnrichment

variable {S T : SSet.{u}} (t : T ⟶ S)

/-- The right-adjoint mate for the realization of the actual base map. -/
def pullbackIso (F : Diagrams S) :
    (SharpPullback.allObjects t).obj ((unstraightening S).obj F) ≅
      (unstraightening T).obj ((diagramPullback t).obj F) :=
  (coherentMarkedUnstraighteningPullbackIso t (coherentRealization.map t)
    (𝟙 _) (𝟙 _) (by simp)).app F

end RSTT.Grothendieck.Straightening
