import FlatParameters.SectionAction

namespace RSTT.FlatParameters.Derivation.SectionProduct
open TT TT.Form TT.Induction Disjunction Distribute
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open GlueLift (mapType pred decode identify preserves)
open RelativeGluing (arrow)
def encodeLift (i b p l : Form) := all (arrow i) fun a =>
  arr (GlueLift.select i b a (app p a)) (app l a)
def liftAll (i t l d : Form) := all t fun x => app l (column i d x)
def entry (k : Disjunction.Binder) (body : Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k (mapType i) fun p => k (GlueLift.pred i) fun l =>
    k (GlueLift.pred i) (body i b p l)
def lifts (i l : Form) := all (U 0) fun t => all (arr i (arrow t)) fun d =>
  arr (liftAll i t l d) (app l (product i t d))
def sends (i p l o : Form) := all (U 0) fun t => all (arr i (arrow t)) fun d =>
  arr (liftAll i t l d) (arr (app o (product i t d))
    (all (arr i (arrow t)) fun e => all (transformation i t d e) fun h =>
      arr (eachColumn i p t d e h) (preserves i (product i t d) (mapRow i t d h)
        (app p (product i t d)) (app p (product i t e)))))
def lifting := entry all fun i b p l _ =>
  arr (GlueLift.decode i b p l) (arr (encodeLift i b p l) (arr (productWith i p) (lifts i l)))
def sending := entry all fun i b p l o =>
  arr (GlueLift.decode i b p l) (arr (GlueLift.identify i b p o) (arr (productWith i p) (sends i p l o)))
def extract (i t d read u : Form) := lam t fun x => two read (column i d x) (app u x)
def raising := lam choices fun lift => entry lam fun i b p l _ =>
  lam (GlueLift.decode i b p l) fun read => lam (encodeLift i b p l) fun write =>
  lam (productWith i p) fun close =>
  lam (U 0) fun t => lam (arr i (arrow t)) fun d => lam (liftAll i t l d) fun u =>
    let f := six lift i b p t d (extract i t d read u)
    two write (product i t d) (app f close)
def passing := lam actionRule fun send => entry lam fun i b p l o =>
  lam (GlueLift.decode i b p l) fun read => lam (GlueLift.identify i b p o) fun compare =>
  lam (productWith i p) fun close =>
  lam (U 0) fun t => lam (arr i (arrow t)) fun d => lam (liftAll i t l d) fun u =>
  lam (app o (product i t d)) fun z =>
    let f := six send i b p t d (extract i t d read u)
    two f close (two compare (product i t d) z)
def raisingArgs := arr choices lifting
def passingArgs := arr actionRule sending
theorem raisingChecked : Every .empty (raising 0) (raisingArgs 0) :=
  validate (by unfold accepts; decide +kernel)

theorem passingChecked : Every .empty (passing 0) (passingArgs 0) :=
  validate (by unfold accepts; decide +kernel)


def raiseOp := Expr.two .app (raising 0) chosenOp
def passOp := Expr.two .app (passing 0) actionOp
theorem raiseReady : Every .empty raiseOp (lifting 0) := raisingChecked.app chosenReady
theorem passReady : Every .empty passOp (sending 0) := passingChecked.app actionReady
end RSTT.FlatParameters.Derivation.SectionProduct
