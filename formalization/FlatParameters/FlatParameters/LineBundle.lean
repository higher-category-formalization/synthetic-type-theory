import FlatParameters.LineSetup

namespace RSTT.FlatParameters.Derivation.ProductLine
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

def inputs (i r s l j t d : Form) := Form.prod (component i r t d)
  (Form.prod (component i s t d) (Form.prod (liftAll i t l d) (liftAll i t j d)))
def output (i r s l j a : Form) := Form.prod (lineData i r s l a) (app j a)
def passage (i r s l j : Form) :=
  all (U 0) fun t => all (arr i (arrow t)) fun d =>
    arr (inputs i r s l j t d) (output i r s l j (product i t d))
def bundle (k : Disjunction.Binder)
    (u : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k test fun r => k test fun s =>
  k (GlueLift.pred i) fun l => k (GlueLift.pred i) fun j =>
  k (closedAt r) fun hr => k (closedAt s) fun hs => k (lifts i l) fun hl =>
    k (lifts i j) (u i r s l j hr hs hl)
def bundleType := bundle all fun i r s l j _ _ _ _ => passage i r s l j
def bundleBody := lam rowClosed fun q => bundle lam fun i r s l j hr hs hl hj =>
  lam (U 0) fun t => lam (arr i (arrow t)) fun d => lam (inputs i r s l j t d) fun w =>
    let a := product i t d
    let p := six q i r hr t d (fst w)
    let y := six q i s hs t d (fst (snd w))
    let z := three hl t d (fst (snd (snd w)))
    let m := three hj t d (snd (snd (snd w)))
    let v := pair (Form.prod (RelativeGluing.atEach i s a) (app l a)) y z
    pair (output i r s l j a) (pair (lineData i r s l a) p v) m
def bundleArgs := arr rowClosed bundleType
theorem bundleBodyChecked : Every .empty (bundleBody 0) (bundleArgs 0) :=
  validate (by unfold accepts; decide +kernel)



def bundleOp := Expr.two .app (bundleBody 0) (rowsOf 0)
theorem bundleReady : Every .empty bundleOp (bundleType 0) :=
  bundleBodyChecked.app rowsOfChecked
end RSTT.FlatParameters.Derivation.ProductLine
