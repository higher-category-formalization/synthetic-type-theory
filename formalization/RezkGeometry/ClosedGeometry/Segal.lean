import ClosedGeometry.Stage
import RezkGeometry.Rezk

/-! Apply the actual interpretation of the two proofs in RS 5.5
before passing to the external horn restriction. -/
namespace RSTT.Simplicial.Split.ClosedGeometry
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {X : Double.{u}} (h : IsReedyFibrant (obj X))
open Classified

theorem closed_segal {A : Ty sig 0 0} (t : IsType B .nil A) :
    Classified.Valid h (isSegal A) ↔ IsSegalSpace (obj (interpretation h t).total) :=
  (valid_iff h (segalForm t)).trans
    (atStage (Classified.model h) (Γ:=Free.Γ) t (FreeSegal.input h))

end
end RSTT.Simplicial.Split.ClosedGeometry
