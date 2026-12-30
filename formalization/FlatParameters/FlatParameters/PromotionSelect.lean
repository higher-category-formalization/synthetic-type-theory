import FlatParameters.PromotionTriangle
import FlatParameters.GluingCone

/-! Extending the competing side in the original homotopy fiber,
including its prescribed comparison path at the corner. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Geometry
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

def inputs (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  system bind fun i b m v r h d =>
  bind (liftData i m d) fun t => bind (returns i d r t) (k i b m v r h d t)

def headLaw := inputs all fun i b _ v _ _ d t _ =>
  let f := canonical i b d v t
  all (two d b b) fun x => eq (app (app f x) b) x
def endLaw := inputs all fun i _ m _ r _ d t _ =>
  let g := edge i (diagonal i d)
  let z := intoDiag i m d r t
  all g fun w => eq (app z w) w

def vertexTerm := inputs lam fun _ b m v r h d t u => vertices b m d v r h t u

def endTerm := lam GluingHorn.fe fun ext =>
  inputs lam fun i _ m _ r _ d t u =>
    let g := edge i (diagonal i d)
    let z := intoDiag i m d r t
    lam g fun w => five ext i (diagonal i d) (app z w) w (lam i fun y => two u y (app w y))

theorem vertexChecked : Every .empty (vertexTerm 0) (headLaw 0) :=
  validate (by unfold accepts; decide +kernel)
theorem endChecked : Every .empty (endTerm 0) (arr GluingHorn.fe endLaw 0) :=
  validate (by unfold accepts; decide +kernel)

def selected (i b m v r h d t : Form) :=
  let a := two d b b
  let s := edge i (bottom i b d)
  let g := edge i (diagonal i d)
  let k := eval i (bottom i b d) b
  let l := eval i (diagonal i d) b
  let f := canonical i b d v t
  let z := intoDiag i m d r t
  let q := intoPath i b m d v r h t
  all a fun x => all g fun w => all (eq (app k (app f x)) (app l w)) fun p =>
    eq (record s g k l (app f (app l w)) (app z w) (app q w))
       (record s g k l (app f x) w p)

def found := inputs all fun i b m v r h d t _ => selected i b m v r h d t

def use (op i b m v r h d t u : Form) := three (six op i b m v r h) d t u

def selectTerm := lam matched fun adjust => lam headLaw fun vertex => lam endLaw fun endpoint =>
  inputs lam fun i b m v r h d t u =>
    let a := two d b b
    let s := edge i (bottom i b d)
    let g := edge i (diagonal i d)
    let k := eval i (bottom i b d) b
    let l := eval i (diagonal i d) b
    let f := canonical i b d v t
    let z := intoDiag i m d r t
    let q := intoPath i b m d v r h t
    let o := use vertex i b m v r h d t u
    let c := use endpoint i b m v r h d t u
    four (six adjust a s g k l f) o z c q

def selectArgs := arr matched (arr headLaw (arr endLaw found))
theorem selectChecked : Every .empty (selectTerm 0) (selectArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def selectOp := Expr.two .app (evaluate (selectTerm 0) matchOp.read (vertexTerm 0))
  (.two .app (endTerm 0) extProof.read)
theorem selectReady : Every .empty selectOp (found 0) :=
  ((selectChecked.app matchedReady).app vertexChecked).app (endChecked.app GluingHorn.feTyped)

end RSTT.FlatParameters.Derivation.Promotion.Geometry
