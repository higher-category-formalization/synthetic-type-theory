import FlatParameters.MarkedSubGraph

/-! Compute substitutions through the selected lift data before adjoining their open proofs. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open GlueLift (atLines decoratedOn projections ordinate bindTests markMap)
open RelativeGluing (atEach graph product family glued)
open GluingHorn (mapTo)
set_option maxRecDepth 32000
set_option maxHeartbeats 5900000

open Transpose (add)
open Promotion.DiagramTest (P)
open GlueLift (Selected)
def setInputs (l u x f g h sf sg : Expr) :=
  let a := add (add (fun _ => .univ 0) (I 0)) (lo 0)
  let b := add (add a (P 0)) Categories.simplicial
  let c := add (add b l) u
  let d := add (add (add (add c x) f) g) h
  add (add d sf) sg
def parameters := setInputs (.var 7) (.var 6) (.var 3) (.var 2) (.var 1) (.var 0) (.var 5) (.var 4)
def inputSelection := decoratedOn Variables.i Variables.b Variables.m
  Variables.x Variables.f Variables.g Variables.h 12
def clients (l u x f g h sf sg : Expr) :=
  let c := add (add (add (add (fun _ => .univ 0) l) u) sf) sg
  add (add (add (add c x) f) g) h
theorem selectedEq : sub parameters inputSelection = GlueLift.selectedBody := by
  decide +kernel
theorem choice (l u x f g h sf sg : Expr) :
    sub (setInputs l u x f g h sf sg) inputSelection = Selected x f g h := by
  let v := clients l u x f g h sf sg
  have r : sub (setInputs l u x f g h sf sg) inputSelection = sub v (sub parameters inputSelection) := by
    rw [sub_sub]
    apply subAgree _ _ _ 12 (by decide +kernel)
    intro k h
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
    | n+12 => omega
  rw [r,selectedEq,Selected,substituteGraph _ _ _ _ GlueLift.selectedBody (by decide +kernel)]
  apply subAgree _ _ _ 4 (by decide +kernel)
  intro k h
  match k with
  | 0 | 1 | 2 | 3 => rfl
  | n+4 => omega

end RSTT.FlatParameters.Derivation.MarkedRows
