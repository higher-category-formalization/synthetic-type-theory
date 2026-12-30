import Straightening.DiagramRestriction
import HigherToposTheory.Chapter3.MarkedPresheafChangeOfLabelQuillen

/-! Simplicially enriched diagram restriction along the coherent realization. -/
open CategoryTheory SSet HigherToposTheory
open HigherToposTheory.MarkedSimplicialPresheafDiagram
noncomputable section
universe u
namespace RSTT.Grothendieck.Straightening

attribute [local instance] sharpDiagramOrdinaryEnrichment
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

variable {S T : SSet.{u}} (t : T ⟶ S)

def diagramPullback : EnrichedFunctor SSet.{u} (Enriched.Diagrams S) (Enriched.Diagrams T) :=
  DiagramRestriction.functor (coherentRealization.map t)

theorem diagramPullback_obj (F : Enriched.Diagrams S) :
    (diagramPullback t).obj F =
      (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map t)).obj F := rfl

theorem diagramPullback_proj (F G : Enriched.Diagrams S) (x : Enriched.Label T) :
    (diagramPullback t).map F G ≫
      diagramSharpMapProj ((diagramPullback t).obj F) ((diagramPullback t).obj G) x =
    diagramSharpMapProj F G ((coherentRealization.map t).obj x) :=
  DiagramRestriction.proj _ _ _ _


open HomotopicalAlgebra Limits
attribute [local instance] Enriched.diagramModel

theorem diagramPullback_fibrant (F : Enriched.Diagrams S) [IsFibrant F] :
    IsFibrant ((diagramPullback t).obj F) := by
  let i := coherentRealization.map t
  let R := MarkedSimplicialPresheafDiagram.restrict i
  let := (MarkedSimplicialPresheafDiagram.extendAdjunction i).isRightAdjoint
  have ht := terminalIsTerminal.isTerminalObj R _
  refine (isFibrant_iff_of_isTerminal (R.map (terminal.from F)) ht).mpr ?_
  rw [fibration_iff,(Enriched.models T).diagFib]
  have h := mem_fibrations (terminal.from F)
  rw [(Enriched.models S).diagFib] at h
  exact projectiveFibrations_restrict i _ h

end RSTT.Grothendieck.Straightening
