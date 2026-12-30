import FlatParameters.LineGeometry

namespace RSTT.FlatParameters.Derivation.ProductLine
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open RelativeGluing (atEach familyMap)
open GlueLift (preserves)

def lineData (i r s l : Form) (d : Form) :=
  Form.prod (atEach i r d) (Form.prod (atEach i s d) (app l d))
def compareRule (i r s o : Form) :=
  all (arrow i) fun a => arr (atEach i r a) (arr (atEach i s a) (app o a))
def endMap (a b h x : Form) := isEquiv (app a x) (app b x) (app h x)
def ends (b e j a c h : Form) := Form.prod (endMap a c h b)
  (Form.prod (endMap a c h e) (Form.prod (app j a) (app j c)))
def needed (i b e r s l j a c h : Form) :=
  Form.prod (lineData i r s l a) (Form.prod (lineData i r s l c) (ends b e j a c h))
def acts (i a c h : Form) :=
  isEquiv (rows i a) (rows i c) (lam (rows i a) (GlueLift.project i h))
def shortRule (i b e p r s l j : Form) :=
  all (arrow i) fun a => all (arrow i) fun c => all (familyMap i a c) fun h =>
    arr (preserves i a h (app p a) (app p c)) (arr (needed i b e r s l j a c h) (acts i a c h))

def component (i r t d : Form) := all t fun x => atEach i r (column i d x)
def rowClosed := all (U 0) fun i => all test fun r => arr (closedAt r) (
  all (U 0) fun t => all (arr i (arrow t)) fun d =>
    arr (component i r t d) (atEach i r (product i t d)))
def rowsOf := lam (U 0) fun i => lam test fun r => lam (closedAt r) fun k =>
  lam (U 0) fun t => lam (arr i (arrow t)) fun d => lam (component i r t d) fun u =>
    lam i fun x => three k t (app d x) (lam t fun a => two u a x)
theorem rowsOfChecked : Every .empty (rowsOf 0) (rowClosed 0) :=
  validate (by unfold accepts; decide +kernel)



end RSTT.FlatParameters.Derivation.ProductLine
