import OpenReedy.Moves
import Foundation.Semantics.Descent.Termination

/-!
# Pointwise determinacy at a fixed closed measure
-/
namespace RSTT.Simplicial.Split.Open
open Ordinary Transfer Transfer.Double Families Geometry
open Tagged (Elem)
noncomputable section
universe u

open Descent Descent.Access
variable {L : Profile}

def Determined (t : Table.{u} L) (z : Closed sig) : Prop :=
  ∀ {n m : Nat} {B : Stage n} {X : Double.{u}} {e : Env B m X}
    {a : Tm sig n m} {v w : Elem X}, WF B.cube B.faces → close a = z →
    Eval (@t) e a v → Eval (@t) e a w → v.type = w.type → v = w

def closedType {n m : Nat} (A : Ty sig n m) : Ty sig 0 0 :=
  (A.ps (fun _ => .unit)).sub (fun _ => .unit)

def Contents (t : Table.{u} L) {n m : Nat} (A : Ty sig n m) : Prop :=
  ∀ {z}, Inside (closedType A) z → Determined (@t) z

end
end RSTT.Simplicial.Split.Open
