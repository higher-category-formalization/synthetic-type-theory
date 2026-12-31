import FlatParameters.AdjustedTransportPair

/-! A square law with the source and target expressed in independently chosen coordinates. -/
namespace RSTT.FlatParameters.Derivation.AdjustedTransport
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open TT.Form TT.Induction Disjunction
open RelativeGluing (arrow rows product slice specialize)
open GluingHorn (mapTo)
open Transport35.Square (horizontal diag)

namespace Path
def base (i b r k : Form) := lam i fun j => two r (app k j) b
def long (i r k : Form) := lam i fun j => two r (app k j) j
def law (i b e a w r k : Form) :=
  all (app a (two r (app k b) b)) fun z =>
    eq (two w (long i r k) z) (two w (app r (app k e)) (two w (base i b r k) z))
def data (o : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  o (U 0) fun i => o i fun b => o i fun e => o (Relative.isSet i) fun si =>
  o (U 0) fun t => o (Relative.isSet t) fun s => o (arrow t) fun a =>
  o (Motion.lifts i b e t a) fun w => o (arr i (arr i t)) fun r => o (arr i i) fun k =>
  o (law i b e a w r k) (body i b e si t s a w r k)

def low (i b a r : Form) := lam i fun j => app a (two r j b)
def run (i b e a w r k x p y q z : Form) :=
  let d := low i b a r
  let u := carry 0 i d x z (app k b) p
  carry 0 i d (app k e) (two w (base i b r k) u) y q

def conclusion (i b e t a w r k x p y q : Form) :=
  arr (eq (app r x) (long i r k))
    (all (eq (two r x e) (two r y e)) fun h =>
      all (app a (two r x b)) fun z =>
        eq (Motion.value t a w e (app r x) (app r y) h z)
          (two w (app r y) (run i b e a w r k x p y q z)))
def motive (i b e t a w r k : Form) :=
  lam i fun x => lam (eq x (app k b)) fun p =>
  lam i fun y => lam (eq (app k e) y) (conclusion i b e t a w r k x p y)
def rule := data all fun i b e _ t _ a w r k _ =>
  all i fun x => all (eq x (app k b)) fun p => all i fun y =>
  all (eq (app k e) y) (conclusion i b e t a w r k x p y)

def proof := lam Motion.rule fun change => lam Pair.rule fun eliminate =>
  data lam fun i b e si t s a w r k action =>
    let x := app k b
    let y := app k e
    let f := app r x
    let d := long i r k
    let u := six change i b e t s a
    let initial := lam (eq f d) fun p => lam (eq (two r x e) (two r y e)) fun h =>
      lam (app a (two r x b)) fun z =>
        let first := app (six u w f d p (refl (app f b)) h) z
        let l := Motion.value t a w e f (app r y) h z
        let m := two w d z
        let n := two w (app r y) (two w (base i b r k) z)
        chain 0 (app a (two r y e)) l m n first (app action z)
    six eliminate i si x y (motive i b e t a w r k) initial

def signature := arr Motion.rule (arr Pair.rule rule)
theorem checked : Every .empty (proof 0) (signature 0) :=
  validate (by unfold accepts; decide +kernel)
def op := evaluate (proof 0) (Motion.proof 0) (Pair.proof 0)
theorem ready : Every .empty op (rule 0) := (checked.app Motion.checked).app Pair.checked
end Path
end RSTT.FlatParameters.Derivation.AdjustedTransport
