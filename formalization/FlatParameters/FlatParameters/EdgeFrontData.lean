import FlatParameters.PromotionTriangle
import FlatParameters.SliceProjection
import FlatParameters.GluingCutClosure

/-! The first projection fiber of a pullback with different source types. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open Promotion.Geometry (edges part record)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def front (a s g k l f : Form) :=
  lam (Form.sum (edges s g k l) fun z => eq (fst z) f) fun w =>
    let z := fst w
    let y := fst (snd z)
    let x := app l y
    let u := app k (fst z)
    pair (Form.fiber g l (app k f)) y (chain 0 a x u (app k f)
      (back 0 a u x (snd (snd z))) (ap k (snd w)))
def frontRule := all (U 0) fun a => all (U 0) fun s => all (U 0) fun g =>
  all (arr s a) fun k => all (arr g a) fun l => all s fun f =>
  isEquiv (Form.sum (edges s g k l) fun z => eq (fst z) f) (Form.fiber g l (app k f))
    (front a s g k l f)

namespace Front
def args (b : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form) :=
  b (U 0) fun a => b (U 0) fun s => b (U 0) fun g =>
  b (arr s a) fun k => b (arr g a) fun l => b s (body a s g k l)
def fixed (s g k l f : Form) := Form.sum (edges s g k l) fun z => eq (fst z) f
def atStart (s g k l f y e : Form) := pair (fixed s g k l f) (record s g k l f y e) (refl f)
def restore (a s g k l f : Form) := lam (Form.fiber g l (app k f)) fun w =>
  atStart s g k l f (fst w) (back 0 a (app l (fst w)) (app k f) (snd w))
def towards (a s g k l : Form) := lam s (front a s g k l)
def backward (a s g k l : Form) := lam s (restore a s g k l)

def twice := all (U 0) fun a => all a fun x => all a fun y =>
  all (eq x y) fun e => eq (back 0 a y x (back 0 a x y e)) e
theorem twiceReady : Every .empty (Slice.inverseLaw 0).read (twice 0) := Slice.inverseLawTyped

def baseStep := lam twice fun inv => args lam fun a s g k l f =>
  lam g fun y => lam (eq (app k f) (app l y)) fun e =>
    ap (lam (eq (app k f) (app l y)) (atStart s g k l f y)) (four inv a (app k f) (app l y) e)
def right := args all fun a s g k l f =>
  GluingHorn.triangles (Form.fiber g l (app k f)) (app (towards a s g k l) f) (app (backward a s g k l) f)
def rightBody := lam GluingHorn.pairRule fun split => lam twice fun inv =>
  args lam fun a s g k l f =>
    let p := lam g fun y => eq (app l y) (app k f)
    let b := Form.fiber g l (app k f)
    let m := lam b fun z => eq (app (app (towards a s g k l) f) (app (app (backward a s g k l) f) z)) z
    let t := lam g fun y => lam (app p y) fun e =>
      ap (lam (eq (app l y) (app k f)) (pair b y)) (four inv a (app l y) (app k f) e)
    four split g p m t

def baseOp := Expr.two .app (baseStep 0) (Slice.inverseLaw 0).read
theorem rightChecked : Every .empty (rightBody 0) (arr GluingHorn.pairRule (arr twice right) 0) :=
  validate (by unfold accepts; decide +kernel)
def rightOp := evaluate (rightBody 0) GluingHorn.pairElim.read (Slice.inverseLaw 0).read
theorem rightReady : Every .empty rightOp (right 0) :=
  (rightChecked.app GluingHorn.pairChecked).app twiceReady
end Front

end RSTT.FlatParameters.Derivation.EdgeComposition
