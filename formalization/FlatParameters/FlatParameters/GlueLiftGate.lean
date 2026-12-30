import FlatParameters.GlueLiftInterface

/-! If q(i) gates a fiber D(i), transport a q(0)-indexed family
of marked sections into the gated family. This keeps the original
sections together with all the pointwise comparisons. -/
namespace RSTT.FlatParameters.Derivation.GlueLift
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows atEach)
set_option maxRecDepth 23000
set_option maxHeartbeats 4300000

def gated (i d q : Form) := all i fun j => arr (app q j) (app d j)
def recover (i d q p u : Form) := Form.sum (rows i d) fun v =>
  Form.prod (app p v) (all i fun j => all (app q j) fun a => eq (two u j a) (app v j))
def keeps (i b d q p u : Form) := arr (app q b) (recover i d q p u)

def actual (_i b _d q m u : Form) := all (app q b) fun a => two m a (two u b a)
def assigned (i b d q m p : Form) := all (app q b) fun a =>
  Form.sum (rows i d) fun v => Form.prod (two m a (app v b)) (app p v)
def predicate (_i b d q : Form) := arr (app q b) (arr (app d b) (U 0))

def data (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun i => bind i fun b => bind (arr i (U 0)) fun d =>
  bind (arr i (U 0)) fun q => bind (arr (U 0) (U 0)) fun s =>
  bind (predicate i b d q) fun m => bind (arr (rows i d) (U 0)) fun p =>
  bind (access i b q s) fun ac => bind (atEach i s d) fun sd =>
  bind (assigned i b d q m p) (body i b d q s m p ac sd)

def output (i b d q m p : Form) := Form.sum (gated i d q) fun u =>
  Form.prod (actual i b d q m u) (keeps i b d q p u)
def gateRule := data all fun i b d q _ m p _ _ _ => output i b d q m p

def gateTerm := data lam fun i b d q _ m p ac sd a =>
  let y := fun j => lam (app q b) fun o => app (fst (app a o)) j
  let label := fun j => four ac j (app d j) (app sd j) (y j)
  let u := lam i fun j => fst (label j)
  let e := lam (app q b) fun o =>
    let v := fst (app a o)
    let g := all i fun j => all (app q j) fun x => eq (two u j x) (app v j)
    let k := lam i fun j => lam (app q j) fun x => two (snd (label j)) x o
    pair (recover i d q p u) v (pair (Form.prod (app p v) g) (snd (snd (app a o))) k)
  let z := lam (app q b) fun o =>
    let v := app (fst (app a o)) b
    let t := back 0 (app d b) (two u b o) v (two (snd (label b)) o o)
    carry 0 (app d b) (app m o) v (fst (snd (app a o))) (two u b o) t
  pair (output i b d q m p) u (pair (Form.prod (actual i b d q m u) (keeps i b d q p u)) z e)

theorem gateChecked : Every .empty (gateTerm 0) (gateRule 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.GlueLift
