import FlatParameters.SingletonMapFiber

/-! Use the selected local lift of x on the constant source family.
Stationarity identifies this lift with the actual constant line.
A preserving map therefore sends every constant x to a stationary
line. This gives equalities at all parameters of the interval. -/
namespace RSTT.FlatParameters.Derivation.Preserved38
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Frame
open GlueLift (markMap mapType)
open VerticalTransport (constantAt)

def lifts (i b m a : Form) := GlueLift.select i b (const i a) (app m (const i a))
def marked (i m a : Form) := all a fun x => two m (const i a) (const i x)
def introType := all (U 0) fun i => all i fun b => all (mapType i) fun m => all (U 0) fun a =>
  arr (constantAt i m a) (arr (lifts i b m a) (marked i m a))
def intro := lam GluingHorn.fe fun ext =>
  lam (U 0) fun i => lam i fun b => lam (mapType i) fun m => lam (U 0) fun a =>
  lam (constantAt i m a) fun stat => lam (lifts i b m a) fun w => lam a fun x =>
    let z := app w x
    let t := fst z
    let p := snd (snd z)
    let step := lam i fun j =>
      chain 0 a (app t j) (app t b) x (four stat t p j b) (fst (snd z))
    let k := five ext i (const i a) t (const i x) step
    carry 0 (arr i a) (app m (const i a)) t p (const i x) k

theorem introChecked : Every .empty (intro 0) (arr GluingHorn.fe introType 0) :=
  validate (by unfold accepts; decide +kernel)
def introOp := Expr.two .app (intro 0) extProof.read
theorem introReady : Every .empty introOp (introType 0) := introChecked.app GluingHorn.feTyped

def lines (i m a d h : Form) := markMap i m i (const i a) (const i d) h
def pointwise (i h : Form) := all i fun j => all i fun k => eq (app h j) (app h k)
def inputs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun i => bind i fun b => bind (mapType i) fun m =>
  bind (U 0) fun a => bind (U 0) fun d =>
  bind (constantAt i m a) fun sa => bind (constantAt i m d) fun sd =>
  bind (lifts i b m a) fun w => bind (arr i (arr a d)) fun h => bind (lines i m a d h)
    (body i b m a d sa sd w h)
def goal := inputs all fun i _ _ _ _ _ _ _ h _ => pointwise i h
def proof := lam GluingHorn.fe fun ext => lam introType fun markedAt =>
  inputs lam fun i b m a d sa sd w h keep =>
    let lift := six markedAt i b m a sa w
    let line := app keep (lam i id)
    lam i fun j => lam i fun k =>
      let step := lam a fun x =>
        let f := lam i fun t => two h t x
        let p := two line (const i x) (app lift x)
        four sd f p j k
      five ext a (const a d) (app h j) (app h k) step
def args := arr GluingHorn.fe (arr introType goal)
theorem proofChecked : Every .empty (proof 0) (args 0) :=
  validate (by unfold accepts; decide +kernel)
def op := evaluate (proof 0) extProof.read introOp
theorem ready : Every .empty op (goal 0) :=
  (proofChecked.app GluingHorn.feTyped).app introReady

def asConstant := inputs all fun i b _ _ _ _ _ _ h _ => eq h (const i (app h b))
def close := lam GluingHorn.fe fun ext => lam goal fun p =>
  inputs lam fun i b m a d sa sd w h keep =>
    let q := four (six p i b m a d sa) sd w h keep
    five ext i (const i (arr a d)) h (const i (app h b)) (lam i fun j => two q j b)
def closeArgs := arr GluingHorn.fe (arr goal asConstant)
theorem closeChecked : Every .empty (close 0) (closeArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def constantOp := evaluate (close 0) extProof.read op
theorem constantReady : Every .empty constantOp (asConstant 0) :=
  (closeChecked.app GluingHorn.feTyped).app ready

end Frame
end RSTT.FlatParameters.Derivation.Preserved38
