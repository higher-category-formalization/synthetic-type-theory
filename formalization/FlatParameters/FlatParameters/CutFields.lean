import FlatParameters.CutInputs

namespace RSTT.FlatParameters.Derivation.CutComposition
open TT TT.Form TT.Induction Disjunction Horn Relative.Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! Use the exact uncurried witness supplied by packedResult.
For the pointwise conclusion expose the two edges separately. -/

def packing (a b e m v w r d n : Form) :=
  all (U 0) fun t => arr (condition a b e m t)
  (all (arr a t) fun x => all (arr a t) fun y =>
    all (eq (app x e) (app y b)) fun p => all a fun i =>
    arr (Relative.Shift.tailAt a e n x i) (arr (Relative.Shift.tailAt a e n y i)
      (Relative.Shift.augmented a b e m v w r d t x y p i)))

def edges (a b e m v w d x y i f : Form) :=
  Form.prod (Disjunction.agreement a (lower a b m v) f x)
    (Form.prod (Disjunction.agreement a (upper a e m w) f y)
      (Relative.Shift.clippedEdge a m (thin a m d) f i))

def output (a b e m v w d t x y i : Form) :=
  sum (arr (tri a m) t) (edges a b e m v w d x y i)

def extract :=
  frameArgs lam fun a b e m _ v w r d _ =>
  lam (U 0) fun t => lam (arr a t) fun x => lam (arr a t) fun y =>
  lam (eq (app x e) (app y b)) fun p => lam a fun i =>
  lam (Relative.Shift.augmented a b e m v w r d t x y p i) fun z =>
    let k := fst z
    let f := fst k
    let s := snd k
    let q := Form.prod (Disjunction.agreement a (upper a e m w) f y)
      (Relative.Shift.clippedEdge a m (thin a m d) f i)
    let u := pair q (fst (snd s)) (snd z)
    let bdy := pair (edges a b e m v w d x y i f) (fst s) u
    pair (output a b e m v w d t x y i) f bdy

def extractType := frameArgs all fun a b e m _ v w r d _ =>
  all (U 0) fun t => all (arr a t) fun x => all (arr a t) fun y =>
  all (eq (app x e) (app y b)) fun p => all a fun i =>
  arr (Relative.Shift.augmented a b e m v w r d t x y p i)
    (output a b e m v w d t x y i)

theorem extractChecked : Every .empty (extract 0) (extractType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.CutComposition
