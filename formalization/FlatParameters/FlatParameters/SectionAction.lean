import FlatParameters.SectionSelected

namespace RSTT.FlatParameters.Derivation.SectionProduct
open TT TT.Form TT.Induction Disjunction Distribute
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open GlueLift (marks mapType project preserves unique)
open RelativeGluing (familyMap rows arrow)
def transformation (i t d e : Form) :=
  all i fun j => all t fun a => arr (two d j a) (two e j a)
def mapRow (i t d h : Form) :=
  lam i fun j => lam (all t (app (app d j))) fun x => lam t fun a => three h j a (app x a)
def eachColumn (i p t d e h : Form) := all t fun a =>
  preserves i (column i d a) (column i h a) (app p (column i d a)) (app p (column i e a))
def setUp (i b p t d : Form) (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form) :=
  let a := product i t d
  k (productWith i p) fun u => k (unique i b a (app p a)) fun m =>
  k (arr i (arrow t)) fun e => k (transformation i t d e) fun h =>
  k (eachColumn i p t d e h) (body u m e h)
def actionRule := lineData all fun i b p t d _ =>
  setUp i b p t d all fun _ _ e h _ =>
    preserves i (product i t d) (mapRow i t d h) (app p (product i t d)) (app p (product i t e))
def actionBody := lam splitRule fun split =>
  lineData lam fun i b p t d s => setUp i b p t d lam fun u m e h k =>
    let a := product i t d
    lam (rows i a) fun v => lam (two p a v) fun g =>
      let z := four (six split i b p t d s) u m v g
      let l := lam t fun x => three k x (column i v x) (app z x)
      four u t e (GlueLift.project i (mapRow i t d h) v) l
def actionArgs := arr splitRule actionRule
theorem actionBodyChecked : Every .empty (actionBody 0) (actionArgs 0) :=
  validate (by unfold accepts; decide +kernel)


def actionOp := Expr.two .app (actionBody 0) splitOp
theorem actionReady : Every .empty actionOp (actionRule 0) := actionBodyChecked.app splitReady
end RSTT.FlatParameters.Derivation.SectionProduct
