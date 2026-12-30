import FlatParameters.HornCorner

namespace RSTT.FlatParameters.Derivation.Seam
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! Evaluation on the actual edges, retaining the common-corner
condition as a third dependent field. -/

def boundArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form) :=
  frame bind fun a b e m s => bind (lowerBound a b m) fun v => bind (upperBound a e m) fun w =>
  bind (unique a m) fun r => arrows bind a b e fun t x y h =>
  bind (arr (tri a m) t) (body a b e m s v w r t x y h)

def meetLaw (a b e m v w r t x y h f i j : Form) :=
  let u := app f (app (lower a b m v) e)
  let z := app f (app (upper a e m w) b)
  let p := ap (alongOrder a b e m f) (four r b e (app v e) (app w b))
  eq (chain 0 t u (app x e) (app y b) (app i e) h) (chain 0 t u z (app y b) p (app j b))

def edgePair (a b e m v w r t x y h f : Form) :=
  sum (Disjunction.agreement a (lower a b m v) f x) fun i =>
  sum (Disjunction.agreement a (upper a e m w) f y) (meetLaw a b e m v w r t x y h f i)

def bound :=
  lam actualType fun z =>
  boundArgs lam fun a b e m s v w r t x y h f =>
  lam (both a b e m t x y h f) fun d =>
    let i := lam a fun l => app (fst (snd (app d (app (lower a b m v) l)))) (refl b)
    let j := lam a fun l => app (fst (app d (app (upper a e m w) l))) (refl e)
    let k := six (five z a b e m s) t x y h f d
    let c := three k (app v e) (app w b) (four r b e (app v e) (app w b))
    let l := sum (Disjunction.agreement a (upper a e m w) f y) (meetLaw a b e m v w r t x y h f i)
    pair (edgePair a b e m v w r t x y h f) i (pair l j c)

def boundType := boundArgs all fun a b e m _ v w r t x y h f =>
  arr (both a b e m t x y h f) (edgePair a b e m v w r t x y h f)

theorem boundChecked : Every .empty (bound 0) (arr actualType boundType 0) :=
  validate (by unfold accepts; decide +kernel)

def boundOp := app bound atCorner
theorem boundReady : Every .empty (boundOp 0) (boundType 0) :=
  boundChecked.app atCornerChecked

end RSTT.FlatParameters.Derivation.Seam
