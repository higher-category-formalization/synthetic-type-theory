import FlatParameters.EdgeFrontData

/-! Under two dependent pairs, eliminate the path under the first projection. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open Promotion.Geometry (edges part record)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Front
def data (b : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form) :=
  b (U 0) fun a => b (U 0) fun s => b (U 0) fun g => b (arr s a) fun k => b (arr g a) (body a s g k)
def test (s g k l : Form) := all s fun f => arr (fixed s g k l f) (U 0)
def atBase (s g k l t f : Form) := all g fun y => all (eq (app k f) (app l y)) fun e =>
  two t f (atStart s g k l f y e)
def baseAt (s g k l t z : Form) := two t (fst z) (pair (fixed s g k l (fst z)) z (refl (fst z)))
def center := data all fun _ s g k l => all (test s g k l) fun t =>
  arr (all s (atBase s g k l t)) (all (edges s g k l) (baseAt s g k l t))
def centerBody := lam GluingHorn.pairRule fun split =>
  data lam fun _ s g k l => lam (test s g k l) fun t => lam (all s (atBase s g k l t)) fun use =>
    let b := edges s g k l
    let m := lam b (baseAt s g k l t)
    let p := lam s (part g k l)
    let j := lam s fun f =>
      let n := lam (part g k l f) fun v => app m (pair b f v)
      let d := lam g fun y => eq (app k f) (app l y)
      four split g d n (app use f)
    four split s p m j

def eliminate := data all fun _ s g k l => all (test s g k l) fun t =>
  arr (all s (atBase s g k l t)) (all s fun f => all (fixed s g k l f) (two t f))
def eliminateBody := lam GluingHorn.pairRule fun split => lam center fun base =>
  data lam fun a s g k l => lam (test s g k l) fun t => lam (all s (atBase s g k l t)) fun use =>
    lam s fun f =>
    let b := edges s g k l
    let h := lam b fun z => eq (fst z) f
    let u := lam b fun z => lam (eq (fst z) f) fun e =>
      let n := lam s fun w => lam (eq (fst z) w) fun r =>
        two t w (pair (fixed s g k l w) z r)
      induction 0 s (fst z) n (two (six base a s g k l t) use z) f e
    four split b h (app t f) u

theorem centerChecked : Every .empty (centerBody 0) (arr GluingHorn.pairRule center 0) :=
  validate (by unfold accepts; decide +kernel)
def centerOp := Expr.two .app (centerBody 0) GluingHorn.pairElim.read
theorem centerReady : Every .empty centerOp (center 0) :=
  centerChecked.app GluingHorn.pairChecked

theorem eliminateChecked : Every .empty (eliminateBody 0) (arr GluingHorn.pairRule (arr center eliminate) 0) :=
  validate (by unfold accepts; decide +kernel)
def eliminateOp := evaluate (eliminateBody 0) GluingHorn.pairElim.read centerOp
theorem eliminateReady : Every .empty eliminateOp (eliminate 0) :=
  (eliminateChecked.app GluingHorn.pairChecked).app centerReady

end Front

end RSTT.FlatParameters.Derivation.EdgeComposition
