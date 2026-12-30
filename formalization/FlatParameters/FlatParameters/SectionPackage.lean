import FlatParameters.SectionCompare

namespace RSTT.FlatParameters.Derivation.SectionProduct
open TT TT.Form TT.Induction Disjunction Distribute
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open GlueLift (marks mapType unique)
open RelativeGluing (rows)
def each (i p t d v : Form) := all t fun a => two p (column i d a) (column i v a)
def labels (i p t d : Form) := lam (values i t d) (each i p t d)
def endpoint (b t d : Form) := all t (app (app d b))
def liftRule := lineData all fun i b p t d _ =>
  all (endpoint b t d) fun x => Form.sum (values i t d) fun v =>
    Form.prod (eq (app v b) x) (each i p t d v)

def assemble (i t y : Form) := lam i fun z => rowOf t z y
def output (i b p t d x : Form) := Form.sum (values i t d) fun v =>
  Form.prod (eq (app v b) x) (each i p t d v)
def packageRule := bundle all fun i b p t d x _ => output i b p t d x
def packageBody := lam partsType fun h => bundle lam fun i b p t d x y =>
  pair (output i b p t d x) (assemble i t y) (app (six h i b p t d x) y)
def packageArgs := arr partsType packageRule
def produceBody := lam packageRule fun h => lineData lam fun i b p t d s =>
  lam (endpoint b t d) fun x => app (six h i b p t d x) (lam t fun a => two s a (app x a))
def produceArgs := arr packageRule liftRule
theorem packageBodyChecked : Every .empty (packageBody 0) (packageArgs 0) :=
  validate (by unfold accepts; decide +kernel)

theorem produceBodyChecked : Every .empty (produceBody 0) (produceArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def liftOp := Expr.two .app (produceBody 0) (.two .app (packageBody 0) bundleProof)
theorem liftReady : Every .empty liftOp (liftRule 0) :=
  produceBodyChecked.app (packageBodyChecked.app ((partsBodyChecked.app keepChecked).app GluingHorn.feTyped))
end RSTT.FlatParameters.Derivation.SectionProduct
