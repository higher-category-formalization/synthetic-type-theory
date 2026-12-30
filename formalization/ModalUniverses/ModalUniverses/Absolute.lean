import ModalSTT.Counit
import FlatCriterion

/-! The absolute test in Axiom F, at the evaluated counit.
The context of the parameter is the locked terminal context. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4800

namespace World
open Lock Rules OpenCodes.Geometry

open RSTT.Simplicial.Split.Parameter RSTT.RezkComparison RSTT.FlatCriterion

variable (X : Double.{u}) (hx : Fib (terminalMap X))

theorem absolute : Levelwise (actual X hx) ↔ INull X :=
  null_iff hx (resolution X hx) (actual_beta X hx)

theorem groupoid : Levelwise (actual X hx) ↔ RSTT.RezkComparison.GroupoidAxes.GroupoidalCSS (Reedy.obj X) :=
  groupoidal_iff hx (resolution X hx) (actual_beta X hx)

theorem transfer_discrete :
    Nonempty (equivalent (RSTT.FlatCriterion.Internal.carrier (Flat.fibrant (resolution X hx)))
      (RSTT.FlatCriterion.Internal.carrier hx) (RSTT.FlatCriterion.Internal.act (Flat.fibrant (resolution X hx)) hx (actual X hx))).Value ↔
    Nonempty (Classified.interpretation (RSTT.FlatCriterion.fibrant hx)
      (Segal.discreteForm Classified.baseForm)).Value :=
  interpreted hx (resolution X hx) (actual_beta X hx)

end World
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved
