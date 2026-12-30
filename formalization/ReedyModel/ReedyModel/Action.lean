import ReedyModel.Displays
import Diagrams.Geometry.Frames
import Foundation.Semantics.Descent.Conversion

/-!
# Mixed substitution from evaluation in typed environments

The display test concerns formation alone. Element displays then follow
from the existence of a witness of the result type, even on the empty
face where no underlying cells can be inspected.
-/
namespace RSTT.Simplicial.Split.Geometry.Reader
open Ordinary Descent Descent.Coordinates Classifying Transfer
universe u
variable {L : Reader admissible.{u}}

theorem same (t : L.Typed)
    (s : ∀ {X} (A : Code X), (L.typeAt A).d = Layout.ofTy A.expr) :
    SameDisplay L.coords := by
  have elem {X} (x : Classifying.Value X) : (L.termAt x).d = Layout.ofTy x.tp := by
    obtain ⟨A,p,q⟩ := t x
    exact (congrArg Family.d q).trans ((s A).trans (congrArg Layout.ofTy p))
  intro X x y e
  exact (elem x).trans ((congrArg Layout.ofTy e).trans (elem y).symm)

/-- The local inputs needed before one can use semantic cut. -/
structure Action (L : Reader admissible.{u}) : Prop where
  typed : L.Typed
  display : ∀ {X} (A : Code X), (L.typeAt A).d = Layout.ofTy A.expr
  types : ∀ {X Y} (f : Classifying.Arrow Y X) {u},
    L.coords.Inputs f u → L.coords.TracksTypes f u
  terms : ∀ {X Y} (f : Classifying.Arrow Y X) {u},
    L.coords.Inputs f u → L.coords.Tracks f u
  computation : L.coords.Computes
  conversion : L.coords.CastFree
  heads : L.coords.Heads
  formations : L.coords.Formations

namespace Action
variable (a : L.Action)
include a

theorem basic : L.coords.Basic :=
  basicOfWitness (L.witness a.typed a.types a.terms) rfl
    (same a.typed a.display) a.computation a.heads a.formations

theorem coherent : L.coords.Coherent := CastFree.coherent a.conversion a.basic

theorem covers : L.coords.Covers := Geometry.covers a.coherent rfl
  (fun h _ _ _ _ _ => Computes.branches a.computation a.basic.independent h)

theorem reduces {n m} {B : Base theory.bare n} {Γ : Ctx sig n m} {x y A} (s : Step B x y) :
    L.coords.TermEq B Γ x y A :=
  Computes.sound a.computation a.basic.independent s

end Action
end RSTT.Simplicial.Split.Geometry.Reader
