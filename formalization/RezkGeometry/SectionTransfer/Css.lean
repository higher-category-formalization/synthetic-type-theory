import SectionTransfer.Tests
import RezkGeometry.Rezk

/-! Applying RS 10.9 to a free complete Segal space. -/
namespace RSTT.Simplicial.Split.Classified
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open RSTT.RezkComparison RSTT.RezkComparison.Internal External
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {X : Double.{u}} (h : IsReedyFibrant (obj X)) {A : Ty sig 0 0} {I : Cube sig}

theorem tests (t : IsType B .nil A) :
    Nonempty (interpretation h (rezkForm t)).Value ↔ Real.ReedyTests (model h) B .nil A :=
  (valid_iff h _).symm.trans (Real.tests_iff t)

theorem baseTests :
    Real.ReedyTests (model h) B .nil Free.X ↔ IsCompleteSegalSpaceSpec (obj X) :=
  (Real.tests_iff baseForm).symm.trans (css h)

theorem ordinaryTests (t : IsType B .nil A) (r : IsCompleteSegalSpaceSpec (obj X)) :
    Real.ReedyTests (model h) B .nil (A.arrow Free.X) :=
  Real.ordinaryTests t baseForm ((baseTests h).mpr r)

theorem shapeTests (K : Shape I) (r : IsCompleteSegalSpaceSpec (obj X)) :
    Real.ReedyTests (model h) B .nil (.diagram K Free.X) :=
  Real.shapeTests K baseForm ((baseTests h).mpr r)

theorem ordinaryRezk (t : IsType B .nil A) (r : IsCompleteSegalSpaceSpec (obj X)) :
    Nonempty (interpretation h (rezkForm (t.arr baseForm))).Value :=
  (tests h _).mpr (ordinaryTests h t r)

theorem shapeRezk (K : Shape I) (r : IsCompleteSegalSpaceSpec (obj X)) :
    Nonempty (interpretation h (rezkForm (Diagram.form K baseForm))).Value :=
  (tests h _).mpr (shapeTests h K r)

end
end RSTT.Simplicial.Split.Classified
