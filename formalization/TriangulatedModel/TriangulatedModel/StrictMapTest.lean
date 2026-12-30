import TriangulatedModel.StrictMapAction

/-!
# A fixed three-atom signature for testing an arbitrary arrow

Two atoms denote types, and the third denotes a map in
contextual form. No test or invertibility assertion occurs
among these hypotheses.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace Context
open ModeAction
namespace StrictFlat

namespace World
open RSTT.ModalSTT
set_option maxRecDepth 4500
set_option maxHeartbeats 1100000

namespace Closed
variable {X Y : Cubes.{u}} [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y)


def source : ModalSTT.Raw := .atom 0
def target : ModalSTT.Raw := .atom 1
def body : ModalSTT.Raw := .atom 2

inductive Given : ModalSTT.Fact ModalSTT.Raw → Prop where
| src : Given (.t (.lock .empty) source)
| tgt : Given (.t (.lock .empty) target)
| map : Given (.m (.ext (.lock .empty) source) (.bodyType .empty source target) body)

abbrev test := ModalSTT.Raw.mapBox .empty source target body

theorem typed : Derives Given (.m (.ext .empty (.box .empty source))
    (.afterBox .empty source target) test) :=
  .mapBox .empty (.hyp Given.src) (.hyp Given.tgt) (.hyp Given.map)

def assign : Nat → Value.{u}
| 0 => .t empty.lock (parameter X)
| 1 => .t empty.lock (parameter Y)
| 2 => .m (empty.lock.extend (parameter X)) (family X Y) (term f)
| _ => .bad

theorem models : Models Given (assign f) := by
  intro j e
  cases e
  · change Holds (.t (eval (assign f) (.lock .empty)) (.t empty.lock (parameter X)))
    simp only [eval,ModalSTT.Raw.lock,ModalSTT.Raw.empty,ModalSTT.Raw.fold_call,
      List.map_cons,List.map_nil,run_empty,run_lock]
    constructor
  · change Holds (.t (eval (assign f) (.lock .empty)) (.t empty.lock (parameter Y)))
    simp only [eval,ModalSTT.Raw.lock,ModalSTT.Raw.empty,ModalSTT.Raw.fold_call,
      List.map_cons,List.map_nil,run_empty,run_lock]
    constructor
  · change Holds (.m (eval (assign f) (.ext (.lock .empty) source))
      (eval (assign f) (.bodyType .empty source target))
      (.m (empty.lock.extend (parameter X)) (family X Y) (term f)))
    have a : eval (assign f) source = .t empty.lock (parameter X) := rfl
    have b : eval (assign f) target = .t empty.lock (parameter Y) := rfl
    unfold eval at *
    simp only [ModalSTT.Raw.lock,ModalSTT.Raw.empty,ModalSTT.Raw.fold_call,ModalSTT.Raw.bodyType,
      ModalSTT.Raw.ext,ModalSTT.Raw.drop,ModalSTT.Raw.pull,
      List.map_cons,List.map_nil,a,b,run_empty,run_lock,run_ext,run_drop,run_pull]
    constructor

abbrev arrowType (X Y : Cubes.{u}) [IsFibrant X] [IsFibrant Y] := BoxMap.after empty (parameter X) (parameter Y)

theorem computed : eval (assign f) test =
    .m (empty.extend (box X)) (arrowType X Y) (result f) := by
  apply BoxMap.eval_map _ _ _ _ (g := .empty) (a := source) (b := target) (t := body)
  · exact run_empty
  all_goals rfl

def Passed :=
  ∃ s : (arrowType X Y).Value,
    eval (assign f) test = .m (empty.extend (box X)) (arrowType X Y) s ∧
      Flat.Invertible ((box Y).pair (box X).projection s)

theorem passed : Passed f ↔ Flat.Invertible (mapped f) := by
  constructor
  · rintro ⟨s,e,h⟩
    rw [computed] at e
    cases e
    exact h
  · exact fun h => ⟨_,computed f,h⟩

theorem criterion : Passed f ↔ WeakEquivalence (point.map f) :=
  (passed f).trans (detected f)

end Closed

end World
end StrictFlat
end Context
end RSTT.Triangulated
