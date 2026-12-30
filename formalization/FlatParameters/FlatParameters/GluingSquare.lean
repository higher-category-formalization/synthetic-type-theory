import FlatParameters.GluingOrdinate

/-! The sorting used here is the one in the original square test.
At a point (x,y) of the triangle the cut is tested at k(x,y). -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

def face (a b e m : Form) := lam (tri a m) fun z => either (top e z) (bot b z)
def ordinate (a m : Form) := lam (tri a m) fun z => fst (snd z)
def along (a m k : Form) := lam (tri a m) fun z => two k (fst z) (fst (snd z))

def faceProof := lam mereEither fun p => lam (U 0) fun a => lam a fun b => lam a fun e =>
  lam (op a) fun m => lam (tri a m) fun z => two p (top e z) (bot b z)

def faceType := all (U 0) fun a => all a fun b => all a fun e => all (op a) fun m =>
  predProp (tri a m) (face a b e m)

theorem faceChecked : Every .empty (faceProof 0) (arr mereEither faceType 0) :=
  validate (by unfold accepts; decide +kernel)

def bottomTerm := lam (introType 0) fun j => lam (U 0) fun a => lam a fun b =>
  lam a fun e => lam (op a) fun m => lam (tri a m) fun z =>
    snd (two j (top e z) (bot b z))

def bottomType := all (U 0) fun a => all a fun b => all a fun e => all (op a) fun m =>
  bottom (tri a m) (face a b e m) b (ordinate a m)

theorem bottomChecked : Every .empty (bottomTerm 0) (arr (introType 0) bottomType 0) :=
  validate (by unfold accepts; decide +kernel)

def onShape (a b e m k : Form) :=
  let t := tri a m
  let h := face a b e m
  let q := zero t b (along a m k)
  all (arr t (U 0)) fun d => arr (simpleOn t a m d)
    (arr (orthogonal t h d) (orthogonal t h (cutAt t q d)))

def onSquares := all (U 0) fun a => all a fun b => all a fun e => all (op a) fun m =>
  arr (set a) (arr (lowerBound a b m) (arr (symmetric a m)
    (arr (squareBounds a e m) (all (op a) (onShape a b e m)))))

def prove := lam estimateType fun estimateAt =>
  lam bottomType fun low => lam faceType fun hp =>
  lam (U 0) fun a => lam a fun b => lam a fun e => lam (op a) fun m =>
  lam (set a) fun s => lam (lowerBound a b m) fun v => lam (symmetric a m) fun w =>
  lam (squareBounds a e m) fun u => lam (op a) fun k =>
    let t := tri a m
    let input := fun z => four u k (fst z) (fst (snd z)) (snd (snd z))
    let l := lam t fun z => fst (input z)
    let r := lam t fun z => snd (input z)
    let p := six estimateAt a b m v w t
    let y := five p (face a b e m) (two k e e) (ordinate a m) (along a m k) (four low a b e m)
    four y l r s (four hp a b e m)

def proofType := arr estimateType (arr bottomType (arr faceType onSquares))

theorem proveChecked : Every .empty (prove 0) (proofType 0) :=
  validate (by unfold accepts; decide +kernel)

def proved := Expr.two .app (evaluate (prove 0) estimate (.two .app (bottomTerm 0) (introOp 0)))
  (.two .app (faceProof 0) propEither)

theorem provedTyped (Γ : Env) : Judges Γ proved (onSquares 0) := by
  have v : Judges Γ (prove 0) (proofType 0) := proveChecked.closed 0 Γ
  have b : Judges Γ (bottomTerm 0) (arr (introType 0) bottomType 0) := bottomChecked.closed 0 Γ
  have f : Judges Γ (faceProof 0) (arr mereEither faceType 0) := faceChecked.closed 0 Γ
  have i := b.app (introTyped Γ 0)
  have p := f.app (propEitherTyped Γ)
  have k := ((v.app (estimateTyped Γ)).app i).app p
  exact k

end RSTT.FlatParameters.Derivation.GluingHorn
