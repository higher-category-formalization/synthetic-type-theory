import FlatParameters.RelativeFreedom

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! One comparison family can be changed at the common vertex.
The other family remains the specified one. -/

def flex (a u i f g : Form) :=
  adjustable a i (lam a fun j => eq (app f (app u j)) (app g (app u j)))

def relaxedArgs (bind : Disjunction.Binder) (left : Bool)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form) :=
  frame bind fun a b e m s => bind (lowerBound a b m) fun v => bind (upperBound a e m) fun w =>
  bind (unique a m) fun r => bind (U 0) fun t => bind (condition a b e m t) fun seg =>
  bind (arr (tri a m) t) fun f => bind (arr (tri a m) t) fun g =>
  let l := lower a b m v
  let k := upper a e m w
  bind (if left then flex a l e f g else rim a l f g) fun x =>
  bind (if left then rim a k f g else flex a k b f g) (body a b e m s v w r t seg f g x)

def relaxed (left : Bool) :=
  lam (imposeEdgeType left) fun p =>
  relaxedArgs lam left fun a b e m _ v w r t _ f g x y =>
    let l := lower a b m v
    let k := upper a e m w
    let u := if left then l else k
    let i := if left then e else b
    let z := if left then app k b else app l e
    let d := five p a i t (compose a f u) (compose a g u)
    let q := four r b e (app v e) (app w b)
    let pf := ap (Seam.alongOrder a b e m f) q
    let pg := ap (Seam.alongOrder a b e m g) q
    let path := if left then app y b else app x e
    let h := if left then x else y
    six d (app f z) (app g z) pf pg path h

def matched (left : Bool) (a b e m v w r t f g x y : Form) :=
  if left then sum (rim a (lower a b m v) f g) fun l => corner a b e m v w r t f g l y
  else sum (rim a (upper a e m w) f g) (corner a b e m v w r t f g x)

def matchedRaw (left : Bool) (a b e m v w r t f g x y : Form) :=
  let l := lower a b m v
  let k := upper a e m w
  let u := if left then l else k
  let i := if left then e else b
  let z := if left then app k b else app l e
  let q := four r b e (app v e) (app w b)
  let pf := ap (Seam.alongOrder a b e m f) q
  let pg := ap (Seam.alongOrder a b e m g) q
  let path := if left then app y b else app x e
  let af := compose a f u
  let ag := compose a g u
  sum (links a af ag) fun h =>
    constraint left t (app af i) (app ag i) (app f z) (app g z) pf pg path (app h i)

def relaxedType (left : Bool) :=
  relaxedArgs all left fun a b e m _ v w r t _ f g x y => matchedRaw left a b e m v w r t f g x y

def relaxedInputs (left : Bool) := arr (imposeEdgeType left) (relaxedType left)
theorem relaxedLChecked : Every .empty (relaxed true 0) (relaxedInputs true 0) :=
  validate (by unfold accepts; decide +kernel)
theorem relaxedRChecked : Every .empty (relaxed false 0) (relaxedInputs false 0) :=
  validate (by unfold accepts; decide +kernel)

def useL := app (relaxed true) reviseL
def useR := app (relaxed false) reviseR
theorem useLReady : Every .empty (useL 0) (relaxedType true 0) :=
  relaxedLChecked.app reviseLChecked
theorem useRReady : Every .empty (useR 0) (relaxedType false 0) :=
  relaxedRChecked.app reviseRChecked

end RSTT.FlatParameters.Derivation.Relative
