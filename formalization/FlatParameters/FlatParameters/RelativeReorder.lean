import FlatParameters.RelativeSplit
import FlatParameters.RelativeCoordinates

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! Reorder the proof arguments before applying the nested Σ
eliminator. Its first argument is a point of the whole simplex. -/

def innerAt (b e u : Form) := cut b e (fst u) (fst (snd u))
def curryD (a m d : Form) := lam a fun i => lam a fun j => lam (ord m j i) fun q =>
  app d (Horn.atPoint a m i j q)
def overTriangle (a b e m d : Form) :=
  lam (tri a m) fun u => arr (innerAt b e u) (app d u)
def ordered (a b e m c : Form) :=
  lam a fun i => lam a fun j => lam (ord m j i) fun q => lam (cut b e i j) fun w =>
    four c i j w q

def compareOrder (a b e m c f : Form) :=
  all a fun i => all a fun j => all (ord m j i) fun q =>
    eq (app f (Horn.atPoint a m i j q)) (three (ordered a b e m c) i j q)

def reorderArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form) :=
  frame bind fun a b e m _ => bind (arr (tri a m) (U 0)) fun d =>
  bind (source a b e m (curryD a m d)) (body a b e m d)

def reordered (a b e m d c : Form) :=
  sum (Induction.sections (tri a m) (overTriangle a b e m d)) (compareOrder a b e m c)

def reorder :=
  lam splitRule fun k =>
  reorderArgs lam fun a b e m d c =>
    four k a m (overTriangle a b e m d) (ordered a b e m c)

def reorderType := reorderArgs all reordered

theorem reorderChecked : Every .empty (reorder 0) (arr splitRule reorderType 0) :=
  validate (by unfold accepts; decide +kernel)

def reorderedOp := Expr.two .app (reorder 0) splitScript.read
theorem reorderReady : Every .empty reorderedOp (reorderType 0) :=
  reorderChecked.app splitChecked

end RSTT.FlatParameters.Derivation.Relative
