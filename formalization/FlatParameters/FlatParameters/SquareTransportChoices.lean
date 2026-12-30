import FlatParameters.SquareTransportGrid

/-! Synthesis of choices on the three sides of a square. -/
namespace RSTT.FlatParameters.Derivation.SquareTransport
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open TT.Form TT.Induction Disjunction
open RelativeGluing (arrow rows product slice specialize)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P pTyped)
open GlueLift (marks select unique mapType)
open Transport35.Square (horizontal diag sweep triangles grid picked)
open Transport35.Faces (condition)

namespace Choice
open Grid (un mark value outcome)
def supplied (i b m x a : Form) :=
  all (arr i x) fun k => mark i b m (mapTo i a k)
def determined (i b m x a : Form) :=
  all (arr i x) fun k => un i b m (mapTo i a k)
def shape (i a q : Form) := lam i fun j => mapTo i a (app q j)
def lower (i b q : Form) := horizontal i q b
def equation (i b e a w q : Form) :=
  all (app a (two q b b)) fun z =>
    eq (value e (app w (diag i q)) z)
      (value e (app w (app q e)) (value e (app w (lower i b q)) z))
def inputs (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (mapType i) fun m =>
  k (U 1) fun x => k (arrow x) fun a => k (supplied i b m x a) fun w =>
  k (determined i b m x a) fun u =>
  k (arr i (arr i x)) fun q =>
  k (Transport35.Square.triangles i b e m (shape i a q)) (body i b e m x a w u q)
def rule := inputs all fun i b e _ _ a w _ q _ => equation i b e a w q
def proof := lam Grid.rule fun gridOp => inputs lam fun i b e m _ a w u q z =>
  let r := six gridOp i b e m (shape i a q) z
  let h := lam i fun j => app w (app q j)
  four r (app w (lower i b q)) (app w (diag i q)) h (app u (diag i q))
theorem checked : Every .empty (proof 0) (arr Grid.rule rule 0) :=
  validate (by unfold accepts; decide +kernel)
def op := Expr.two .app (proof 0) Grid.op
theorem ready : Every .empty op (rule 0) := checked.app Grid.ready

end Choice
end RSTT.FlatParameters.Derivation.SquareTransport
