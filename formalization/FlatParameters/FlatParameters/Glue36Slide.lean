import FlatParameters.Glue36Sweep
import FlatParameters.Glue36Stretch

/-! Let the first coordinate of a segment vary along a line. The lift in the second coordinate is always taken from the given family of choices. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Slide
open GlueLift (mapType)
open Reindex (paths)
open Stretch (ends)
def point (i x a u : Form) := lam i fun j => app a (pair (product x i) u j)
def square (i x v l : Form) := lam i fun j => lam i fun k =>
  pair (product x i) (app v j) (two l j k)
def movement (i b e x a w u : Form) :=
  lam (arr i i) fun l => lam (app (point i x a u) (app l b)) fun z =>
    let t := lam i fun j => pair (product x i) u (app l j)
    app (fst (two w t z)) e
def plane (i x a v : Form) := lam i fun j => point i x a (app v j)
def passengers (i b e x a w v l y z p q t : Form) := lam i fun j =>
  let u := app v j
  move i b e (point i x a u) (movement i b e x a w u)
    (app y j) (app z j) (app l j) (app p j) (app q j) (app t j)

def setup (n : Nat) (k : Disjunction.Binder)
    (f : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (Relative.isSet i) fun s =>
  k (mapType i) fun m => k (U n) fun x => k (arrow (product x i)) fun a =>
  k (Surface.result i b e m (product x i) a) fun r =>
  k (Surface.lifts i b m (product x i) a) fun w => k (arr i x) (f i b e s m x a r w)
def general (i b e : Form) (k : Disjunction.Binder)
    (f : Form → Form → Form → Form → Form → Form) :=
  k (arr i (arr i i)) fun l => k (arr i i) fun y => k (arr i i) fun z =>
  k (paths i y (ends i l b)) fun p => k (paths i (ends i l e) z) (f l y z p)
def rule (n : Nat) := setup n all fun i b e _ m x a _ w v =>
  general i b e all fun l y z p q =>
    let d := plane i x a v
    all (Reindex.overRow i d y) fun t => arr (two m (Reindex.pulled i d y) t)
      (two m (Reindex.pulled i d z) (passengers i b e x a w v l y z p q t))
def proof (n : Nat) := lam Stretch.rule fun h =>
  setup n lam fun i b e s m x a r w v =>
  general i b e lam fun l y z p q =>
    let d := plane i x a v
    let u := square i x v l
    app (six (six h i b e s m d) l y z p q (Surface.pick i u w)) (two r w u)
def args (n : Nat) := arr Stretch.rule (rule n)
theorem checked0 : Every .empty (proof 0 0) (args 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem checked1 : Every .empty (proof 1 0) (args 1 0) :=
  validate (by unfold accepts; decide +kernel)
def op (n : Nat) := Expr.two .app (proof n 0) Stretch.op
theorem ready0 : Every .empty (op 0) (rule 0 0) := checked0.app Stretch.ready
theorem ready1 : Every .empty (op 1) (rule 1 0) := checked1.app Stretch.ready
end Slide

end RSTT.FlatParameters.Derivation.Glue36
