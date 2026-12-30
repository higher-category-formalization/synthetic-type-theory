import FlatParameters.GluingDenseBounds

/-! Pass from the test at unary functions to the cut of any square.
The substitution j ↦ (x ∨ j, j) sends y to (x,y) and 1 to (1,1)
when y ≤ x. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn.LocalCut
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 25000
set_option maxHeartbeats 3800000

def localBounds (m i x e d : Form) := TT.localAt (twoBounds m i x e) d

def endpoints (a e m : Form) :=
  all (arr a a) fun f => all a fun i => all (U 0) fun d =>
    arr (simple a m d) (localBounds m i (app f i) (app f e) d)

def moveRule := all (U 0) fun a => all (op a) fun m => all a fun j =>
  all a fun x => all a fun y => all a fun e => all a fun f => all (U 0) fun d =>
    arr (eq x y) (arr (eq e f) (arr (localBounds m j x e d) (localBounds m j y f d)))

def move := lam (U 0) fun a => lam (op a) fun m => lam a fun j =>
  lam a fun x => lam a fun y => lam a fun e => lam a fun f => lam (U 0) fun d =>
  lam (eq x y) fun p => lam (eq e f) fun q => lam (localBounds m j x e d) fun r =>
    let v := carry 0 a (lam a fun k => localBounds m j k e d) x r y p
    carry 0 a (lam a fun k => localBounds m j y k d) e v f q

def square (a e m : Form) := all (op a) fun k =>
  condition (tri a m) a m
    (bounds (tri a m) m (two k e e) (ordinate a m) (GluingHorn.along a m k))

def squareRule := all (U 0) fun a => all a fun e => all (op a) fun m => all (op a) fun n =>
  arr (aboveJoin a m n) (arr (capJoin a e n) (arr (endpoints a e m) (square a e m)))

def toSquare := lam moveRule fun mv =>
  lam (U 0) fun a => lam a fun e => lam (op a) fun m => lam (op a) fun n =>
  lam (aboveJoin a m n) fun lo => lam (capJoin a e n) fun hi =>
  lam (endpoints a e m) fun u => lam (op a) fun k =>
  lam (arr (tri a m) (U 0)) fun d => lam (simpleOn (tri a m) a m d) fun s =>
  lam (tri a m) fun z =>
    let x := fst z
    let y := fst (snd z)
    let f := lam a fun i => two k (two n x i) i
    let p := ap (lam a fun j => two k j y) (three lo x y (snd (snd z)))
    let q := ap (lam a fun j => two k j e) (app hi x)
    let v := six mv a m y (app f y) (two k x y) (app f e)
    five v (two k e e) (app d z) p q (four u f y (app d z) (app s z))

def cutRule' := all (U 0) fun a => all a fun b => all a fun e => all (op a) fun m =>
  arr (set a) (arr (lowerBound a b m) (arr (symmetric a m)
    (arr (square a e m) (all (op a) (onShape a b e m)))))

def toCut := lam rule fun estimateAt => lam bottomType fun low => lam faceType fun hp =>
  lam (U 0) fun a => lam a fun b => lam a fun e => lam (op a) fun m =>
  lam (set a) fun s => lam (lowerBound a b m) fun v => lam (symmetric a m) fun w =>
  lam (square a e m) fun u => lam (op a) fun k =>
    let t := tri a m
    let p := six estimateAt a b m v w t
    let y := five p (face a b e m) (two k e e) (ordinate a m)
      (GluingHorn.along a m k) (four low a b e m)
    three y s (four hp a b e m) (app u k)

def cutArgs := arr rule (arr bottomType (arr faceType cutRule'))

theorem moveChecked : Every .empty (move 0) (moveRule 0) :=
  validate (by unfold accepts; decide +kernel)
theorem squareChecked : Every .empty (toSquare 0) (arr moveRule squareRule 0) :=
  validate (by unfold accepts; decide +kernel)
theorem cutChecked : Every .empty (toCut 0) (cutArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def cutBySquare := Expr.two .app (evaluate (toCut 0) estimates (.two .app (bottomTerm 0) (introOp 0)))
  (.two .app (faceProof 0) propEither)

theorem cutBySquareTyped (Γ : Env) : Judges Γ cutBySquare (cutRule' 0) := by
  have v : Judges Γ (toCut 0) (cutArgs 0) := cutChecked.closed 0 Γ
  have b : Judges Γ (bottomTerm 0) (arr (introType 0) bottomType 0) := bottomChecked.closed 0 Γ
  have f : Judges Γ (faceProof 0) (arr mereEither faceType 0) := faceChecked.closed 0 Γ
  have i := b.app (introTyped Γ 0)
  have j := f.app (propEitherTyped Γ)
  have t := ((v.app (typed Γ)).app i).app j
  exact t

end RSTT.FlatParameters.Derivation.GluingHorn.LocalCut
