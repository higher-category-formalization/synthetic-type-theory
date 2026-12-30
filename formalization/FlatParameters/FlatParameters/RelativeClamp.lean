import FlatParameters.RelativeCompareAxis

namespace RSTT.FlatParameters.Derivation.Relative.Shift
open TT TT.Form TT.Induction Disjunction Horn Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

/-! For f constant on the upper segment, compare f(t∨(s∧i))
and f(s∧i) by the Segal condition. -/

def tailAt (a e n f i : Form) := all a fun j => eq (app f (two n j i)) (app f e)

def clipArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form → Form → Form → Form) :=
  frameArgs bind fun a b e m s v w r d n =>
  bind (bottomJoin a b n) fun z => bind (topMeet a e m) fun u =>
  bind (U 0) fun t => bind (condition a b e m t) fun seg =>
  bind (arr a t) fun f => bind a fun i =>
  bind (tailAt a e n f i) (body a b e m s v w r d n z u t seg f i)

def clipMap (a m n f i : Form) :=
  lam (tri a m) fun q => app f (two n (fst (snd q)) (two m (fst q) i))
def clipped (a m f i : Form) := lam a fun s => app f (two m s i)

def firstEdge :=
  clipArgs lam fun a _ _ m _ _ _ _ _ _ low _ _ _ f i _ =>
    lam a fun j => ap f (app low (two m j i))

def secondEdge :=
  clipArgs lam fun a b e m _ _ _ _ _ n low high t _ f i h =>
  lam a fun j =>
    let g := app f e
    let x := two m e i
    let u := app high i
    let y := app f x
    let q := two n b i
    let step := chain 0 t y (app f i) (app f q) (ap f u)
      (back 0 t (app f q) (app f i) (ap f (app low i)))
    let c := chain 0 t y (app f q) g step (app h b)
    let v := app f (two n j i)
    let p := ap (lam a fun k => app f (two n j k)) u
    chain 0 t (app f (two n j x)) v y p (chain 0 t v g y (app h j) (back 0 t y g c))

def firstType := clipArgs all fun a b _ m _ _ _ _ _ n _ _ _ _ f i _ =>
  all a fun j => eq (app f (two n b (two m j i))) (app f (two m j i))
def secondType := clipArgs all fun a _ e m _ _ _ _ _ n _ _ _ _ f i _ =>
  all a fun j => eq (app f (two n j (two m e i))) (app f (two m e i))

theorem firstChecked : Every .empty (firstEdge 0) (firstType 0) :=
  validate (by unfold accepts; decide +kernel)

theorem secondChecked : Every .empty (secondEdge 0) (secondType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Relative.Shift
