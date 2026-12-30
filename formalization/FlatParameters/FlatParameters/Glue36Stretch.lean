import FlatParameters.Glue36Reindex

/-! Use pointwise endpoint paths to replace the two raw rows of a square by their prescribed heights. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Stretch
open Reindex (paths pulled overRow moved)
open Transport35.Square (carryAlong)
open GlueLift (mapType)
def ends (i l j : Form) := lam i fun z => two l z j
def grid (i a l : Form) := lam i fun z => lam i fun j => two a z (two l z j)
def inputs (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (Relative.isSet i) fun s =>
  k (mapType i) fun m => k (arr i (arrow i)) fun a =>
  k (arr i (arr i i)) fun l => k (arr i i) fun y => k (arr i i) fun z =>
  k (paths i y (ends i l b)) fun p => k (paths i (ends i l e) z) (body i b e s m a l y z p)
def liftAt (i b m a l : Form) := Transport35.Square.picked i b m (grid i a l)
def tip (i e w u : Form) := lam i fun j => app (fst (two w j (app u j))) e
def result (i b e m a l y z p q w : Form) :=
  all (overRow i a y) fun t =>
    let u := moved i a y (ends i l b) p t
    let v := tip i e w u
    arr (two m (pulled i a y) t) (two m (pulled i a z) (moved i a (ends i l e) z q v))
def rule := inputs all fun i b e _ m a l y z p q => all (liftAt i b m a l) fun w =>
  arr (carryAlong i b e m (grid i a l) w) (result i b e m a l y z p q w)
def proof := lam Reindex.rule fun r =>
  inputs lam fun i b e s m a l y z p q => lam (liftAt i b m a l) fun w =>
    lam (carryAlong i b e m (grid i a l) w) fun sweep =>
    lam (overRow i a y) fun t => lam (two m (pulled i a y) t) fun h =>
      let u := moved i a y (ends i l b) p t
      let v := tip i e w u
      let j := three (six r i s m a y t) h (ends i l b) p
      three (six r i s m a (ends i l e) v) (two sweep u j) z q
theorem checked : Every .empty (proof 0) (arr Reindex.rule rule 0) :=
  validate (by unfold accepts; decide +kernel)
def op := Expr.two .app (proof 0) Reindex.op
theorem ready : Every .empty op (rule 0) := checked.app Reindex.ready

end Stretch

end RSTT.FlatParameters.Derivation.Glue36
