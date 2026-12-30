import FlatParameters.RelativeInd

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! Extension on a square over its top and bottom tests. The fiber
of the shape over the coordinates will be dealt with separately. -/

def grid (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind a fun b => bind a fun e =>
  bind (arr a (arr a (U 0))) fun d =>
  bind (all a fun i => two d i b) fun l =>
  bind (all a fun j => two d e j) fun r =>
  bind (eq (app r b) (app l e)) (body a b e d l r)

def column (a e d r i j p : Form) := carry 0 a (lam a fun z => two d z j) e (app r j) i p
def row (a b d l i j q : Form) := carry 0 a (app d i) b (app l i) j q
def agrees (a b e d l r i j p q : Form) :=
  eq (column a e d r i j p) (row a b d l i j q)

def overlap :=
  grid lam fun a b e d l r h => lam a fun i => lam (eq e i) fun p =>
    let m := lam a fun w => lam (eq e w) fun z =>
      all a fun j => all (eq b j) (agrees a b e d l r w j z)
    let c := lam a fun j => lam (eq b j) fun q =>
      induction 0 a b (lam a fun u => lam (eq b u) (agrees a b e d l r e u (refl e)))
        h j q
    induction 0 a e m c i p

def overlapType := grid all fun a b e d l r _ =>
  all a fun i => all (eq e i) fun p => all a fun j =>
    all (eq b j) (agrees a b e d l r i j p)

theorem overlapChecked : Every .empty (overlap 0) (overlapType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Relative
