import FlatParameters.RelativeExtension

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! Any type local at j admits boundary-preserving extensions of
paths between maps from the codomain of j. -/

def res (a b j t : Form) :=
  lam (arr b t) fun f => compose a f j
def faces (a b j t f g : Form) := links a (app (res a b j t) f) (app (res a b j t) g)
def matchAt (a j k u : Form) := all a fun i => eq (app k (app j i)) (app u i)
def extension (a b j f g u : Form) := sum (links b f g) fun k => matchAt a j k u
def localArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind (U 0) fun b => bind (arr a b) fun j => bind (U 0) fun t =>
  bind (TT.restrictAt a b j t) fun e => bind (arr b t) fun f =>
  bind (arr b t) (body a b j t e f)

def params (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind (U 0) fun b => bind (arr a b) fun j => bind (U 0) fun t =>
  bind (TT.restrictAt a b j t) (body a b j t)

def baseCase (a b j t m : Form) :=
  all (arr b t) fun g => three m g g (pointed a (app (res a b j t) g))

def localType :=
  params all fun a b j t _ =>
  let x := arr b t
  all (all x fun f => all x fun g => arr (faces a b j t f g) (U 0)) fun m =>
  arr (baseCase a b j t m) (all x fun f => all x fun g =>
    all (faces a b j t f g) (three m f g))

def localTerm :=
  lam homType fun k =>
  params lam fun a b j t e => five k a t (arr b t) (res a b j t) e

theorem localChecked : Every .empty (localTerm 0) (arr homType localType 0) :=
  validate (by unfold accepts; decide +kernel)

def localOp := Expr.two .app (localTerm 0) homOp
theorem localReady : Every .empty localOp (localType 0) :=
  localChecked.app homReady

end RSTT.FlatParameters.Derivation.Relative
