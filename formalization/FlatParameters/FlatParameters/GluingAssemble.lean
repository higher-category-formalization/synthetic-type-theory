import FlatParameters.GluingByHorn

/-! Compose the two tests before specializing the shape. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000

def families (t c : Form) := arr t (arr c (U 0))
def rowsOf (t c d q : Form) := lam t fun i => glued c (app d i) (app q i)
def selected (t d f : Form) := lam t fun i => two d i (app f i)
def witnessed (t d q f : Form) := lam t fun i => arr (app q i) (two d i (app f i))
def indexing (t b l r k : Form) :=
  lam t fun i => eq (two k (app l i) (app r i)) b
def onValues (t s c d : Form) := all (arr t c) fun f =>
  all t fun i => app s (two d i (app f i))
def onSections (t h c d : Form) :=
  all (arr t c) fun f => app h (selected t d f)

def rowsTest (t g h : Form) := all (U 0) fun c => all (families t c) fun d =>
  all (arr t (U 0)) fun q => arr (app g c)
    (arr (all (arr t c) fun f => app h (witnessed t d q f)) (app h (rowsOf t c d q)))

def cutTest (a t b l r s h : Form) :=
  all (op a) fun k => all (arr t (U 0)) fun d =>
  arr (all t fun i => app s (app d i))
    (arr (app h d) (app h (cutAt t (indexing t b l r k) d)))

def assembled (a t b l r g s h : Form) :=
  all (U 0) fun c => all (families t c) fun d =>
  all (op a) fun k => arr (app g c)
    (arr (onValues t s c d) (arr (onSections t h c d)
      (app h (rowsOf t c d (indexing t b l r k)))))

def triangleParams (bind : Disjunction.Binder)
    (u : Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind (U 0) fun t => bind a fun b =>
  bind (arr t a) fun l => bind (arr t a) fun r =>
  bind (arr (U 0) (U 0)) fun g => bind (arr (U 0) (U 0)) fun s =>
  bind (arr (arr t (U 0)) (U 0)) (u a t b l r g s)

def assembleArgs := triangleParams all fun a t b l r g s h =>
  arr (rowsTest t g h) (arr (cutTest a t b l r s h) (assembled a t b l r g s h))
def assemble := triangleParams lam fun a t b l r g s h =>
  lam (rowsTest t g h) fun withSum => lam (cutTest a t b l r s h) fun cut =>
  lam (U 0) fun c => lam (families t c) fun d =>
  lam (op a) fun k => lam (app g c) fun e =>
  lam (onValues t s c d) fun v => lam (onSections t h c d) fun u =>
    let z := lam (arr t c) fun f => four cut k (selected t d f) (app v f) (app u f)
    five withSum c d (indexing t b l r k) e z

theorem assembleChecked : Every .empty (assemble 0) (assembleArgs 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.GluingHorn
