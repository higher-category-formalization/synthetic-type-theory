import FlatParameters.RhoProjectionAction

/-! The actual outgoing horn and its projection square for a total triangle. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

namespace Seam

open Pullback (Frame)
def primary (d : Frame) (x a : Form) := arr d.delta (PairPaths.total x a)
def diagram (d : Frame) (h : Form) := lam d.delta fun z => fst (app h z)
def face (d : Frame) (x a h : Form) :=
  let t := arr d.i (PairPaths.total x a)
  let f := d.base h
  let g := d.diag h
  pair (raw d.i d.b x a) f
    (pair (Form.sum t fun v => eq (app f d.b) (app v d.b)) g (d.path h))
def basePoint (d : Frame) (x h : Form) :=
  let p := d.center h
  let u := fst (app p (app d.low d.b))
  let v := fst (app p (app d.refl d.b))
  lam (eq u v) (presented d.i d.b x (first d.i (d.base h)) (first d.i (d.diag h)))
def exactPath (m : Form) (d : Frame) (x a h : Form) :=
  let j := four m d.corner x a (d.center h)
  ap (basePoint d x h) (three j (app d.low d.b) (app d.refl d.b) d.common)
def agreement (d : Frame) (x a h : Form) :=
  eq (app (projection d.i d.b x a) (face d x a h))
    (app (d.restriction x) (diagram d h))
def data (n : Nat) (bind : Disjunction.Binder)
    (body : Frame → Form → Form → Form → Form) :=
  Pullback.shape bind fun d => bind (U n) fun x => bind (arr x (U 0)) fun a =>
    bind (primary d x a) (body d x a)
def plane (n : Nat) := data n lam face
def planeType (n : Nat) := data n all fun d x a _ => raw d.i d.b x a
def commute (n : Nat) := lam (law n) fun m => data n lam (exactPath m)
def commuteType (n : Nat) := arr (law n) (data n all agreement)
theorem planeChecked0 : Every .empty (plane 0 0) (planeType 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem planeChecked1 : Every .empty (plane 1 0) (planeType 1 0) :=
  validate (by unfold accepts; decide +kernel)
theorem commuteChecked0 : Every .empty (commute 0 0) (commuteType 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem commuteChecked1 : Every .empty (commute 1 0) (commuteType 1 0) :=
  validate (by unfold accepts; decide +kernel)
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
