import FlatParameters.RelativeSection

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! The prescribed computations on actual horn points, at every
proof that the specified edge is on the horn. -/

def boundaryArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form) :=
  frame bind fun a b e m s => bind (lowerBound a b m) fun v => bind (upperBound a e m) fun w =>
  bind (unique a m) fun r => bind (arr (tri a m) (U 0)) fun d =>
  let f := curryD a m d
  bind (alongL a b v f) fun l => bind (alongR a e w f) fun k =>
  bind (atCorner b e m v w r f l k) (body a b e m s v w r d l k)

def leftEdge (a b e m v l f : Form) :=
  all a fun i => all (cut b e i b) fun z =>
    eq (app f (atHorn a b e m i b (app v i) z)) (app l i)

def rightEdge (a b e m w k f : Form) :=
  all a fun j => all (cut b e e j) fun z =>
    eq (app f (atHorn a b e m e j (app w j) z)) (app k j)

def patch (a b e m v w d l k : Form) :=
  sum (onHorn a b e m d) fun f =>
    Form.prod (leftEdge a b e m v l f) (rightEdge a b e m w k f)

def toEdges :=
  boundaryArgs lam fun a b e m _ v w _ d l k _ =>
  lam (resultAt a b e m v w (curryD a m d) l k) fun u =>
  lam (atCoordinates a b e m d (fst u)) fun y =>
    let f := fst y
    let q := snd y
    let x := fst u
    let p := lam a fun i => lam (cut b e i b) fun z =>
      chain 0 (app d (Horn.atPoint a m i b (app v i)))
        (app f (atHorn a b e m i b (app v i) z)) (four x i b z (app v i)) (app l i)
        (four q i b (app v i) z) (two (fst (snd u)) i z)
    let r := lam a fun j => lam (cut b e e j) fun z =>
      chain 0 (app d (Horn.atPoint a m e j (app w j)))
        (app f (atHorn a b e m e j (app w j) z)) (four x e j z (app w j)) (app k j)
        (four q e j (app w j) z) (two (snd (snd u)) j z)
    pair (patch a b e m v w d l k) f
      (pair (Form.prod (leftEdge a b e m v l f) (rightEdge a b e m w k f)) p r)

def edgesType := boundaryArgs all fun a b e m _ v w _ d l k _ =>
  all (resultAt a b e m v w (curryD a m d) l k) fun u =>
    arr (atCoordinates a b e m d (fst u)) (patch a b e m v w d l k)

theorem edgesChecked : Every .empty (toEdges 0) (edgesType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Relative
