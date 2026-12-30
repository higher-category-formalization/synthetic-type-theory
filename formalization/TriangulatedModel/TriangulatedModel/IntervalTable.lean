import TriangulatedModel.IntervalLambda
import TriangulatedModel.ModalSyntax
import TriangulatedSyntax.Judgment

/-!
# The level-zero signature of the interval

Use the actual basic symbols of the source theory. Elimination from
the empty family itself is polymorphic in the target display. Its
universe-abstracted term below uses level zero.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


open Scope
namespace Russell

theorem unitBound (X : Cubes.{u+1}) : (unitType X).d.Bounded := by
  intro j y
  let H := Universe.Fiber (Universe.raw.map (unitType X).d.p) y
  have : Subsingleton H := by
    constructor
    intro s t
    apply Subtype.ext
    exact s.2.trans t.2.symm
  exact small_of_injective (f := fun _ : H => ()) (fun _ _ _ => Subsingleton.elim _ _)

end Russell
namespace A2
variable (X : Cubes.{u+1})

def Ground : TT.Basic → Prop
  | .emptyElim n => n = 0
  | .pushElim _ | .sumElim _ | .truncElim _ => False
  | _ => True

def meaning : (c : TT.Basic) → Ground c → Term X
  | .interval, _ => ⟨universeType X,(I X).classify small⟩
  | .unit, _ => ⟨universeType X,(unitType X).classify (Russell.unitBound X)⟩
  | .empty, _ => ⟨universeType X,(empty X).classify empty_small⟩
  | .star, _ => ⟨unitType X,unitTerm X⟩
  | .lo, _ => ⟨I X,value (lo X)⟩
  | .hi, _ => ⟨I X,value (hi X)⟩
  | .meet, _ => ⟨opType X,infimum X⟩
  | .join, _ => ⟨opType X,supremum X⟩
  | .botLe, _ => bind (I X) (path _ _ (botLe (topVar X)))
  | .leTop, _ => bind (I X) (path _ _ (leTop (topVar X)))
  | .leSelf, _ => bind (I X) (path _ _ (leSelf (topVar X)))
  | .orderUnique, _ => orderUnique X
  | .intervalSet, _ => isSet X
  | .apart, _ => apartTerm X
  | .meetComm, _ => two (path _ _ (meetComm (left X) (right X)))
  | .joinComm, _ => two (path _ _ (joinComm (left X) (right X)))
  | .meetAssoc, _ => three (path _ _ (meetAssoc (before X) (nextTo X) (topVar _)))
  | .joinAssoc, _ => three (path _ _ (joinAssoc (before X) (nextTo X) (topVar _)))
  | .meetAbsorb, _ => two (path _ _ (meetAbsorb (left X) (right X)))
  | .joinAbsorb, _ => two (path _ _ (joinAbsorb (left X) (right X)))
  | .meetDistrib, _ => three (path _ _ (meetDistrib (before X) (nextTo X) (topVar _)))
  | .pushElim _, h => False.elim h
  | .sumElim _, h => False.elim h
  | .truncElim _, h => False.elim h
  | .emptyElim 0, _ => impossible X
  | .emptyElim (_n+1), h => False.elim (Nat.succ_ne_zero _ h)

theorem meet_read (i j : X ⟶ interval) :
    apply (X := X) (meaning X .meet trivial).term i j = meet i j := meet_beta _ _

theorem join_read (i j : X ⟶ interval) :
    apply (X := X) (meaning X .join trivial).term i j = join i j := join_beta _ _

end A2
end RSTT.Triangulated.Context
