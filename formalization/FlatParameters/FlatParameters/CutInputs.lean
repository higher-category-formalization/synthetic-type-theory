import FlatParameters.CutBoundaries

namespace RSTT.FlatParameters.Derivation.CutComposition
open TT TT.Form TT.Induction Disjunction Horn Relative.Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! Tail and matching paths after precomposition with a cut. -/

def cuts (a m : Form) := arr a (all a (segment a m))
def startLaw (a b m v u i : Form) :=
  eq (two u b i) (bottom a b m v i)
def finishLaw (a e m d u i : Form) :=
  eq (two u e i) (endpt a m d i)
def tailLaw (a m d n u i : Form) :=
  all a fun j => eq (two u (two n j i) i) (endpt a m d i)

def atCut (a u i f : Form) := lam a fun j => app f (two u j i)
def matchAt (a b m v d i f g : Form) :=
  eq (app f (endpt a m d i)) (app g (bottom a b m v i))

def pointArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  frameArgs bind fun a b e m s v w r d n =>
  bind (cuts a m) fun u => bind a fun i =>
  bind (startLaw a b m v u i) fun z => bind (finishLaw a e m d u i) fun o =>
  bind (tailLaw a m d n u i) fun up => bind (U 0) fun t =>
  bind (condition a b e m t) fun seg => bind (arr (segment a m i) t) fun f =>
  bind (arr (segment a m i) t) fun g =>
  bind (matchAt a b m v d i f g) (body a b e m s v w r d n u i z o up t seg f g)

def matchTerm :=
  pointArgs lam fun a b e m _ v _ _ d _ u i z o _ t _ f g h =>
    let x := app f (endpt a m d i)
    let y := app g (bottom a b m v i)
    let l := app f (two u e i)
    let k := app g (two u b i)
    chain 0 t l x k (ap f o) (chain 0 t x y k h (back 0 t k y (ap g z)))

def matchType := pointArgs all fun _ b e _ _ _ _ _ _ _ u i _ _ _ _ _ f g _ =>
  eq (app f (two u e i)) (app g (two u b i))

def tailTerm (left : Bool) :=
  pointArgs lam fun a _ e m _ _ _ _ d n u i _ o up t _ x y _ =>
  let f := if left then x else y
  lam a fun j =>
    let x := app f (endpt a m d i)
    let l := app f (two u (two n j i) i)
    let k := app f (two u e i)
    chain 0 t l x k (ap f (app up j)) (back 0 t k x (ap f o))

def tailType (left : Bool) := pointArgs all fun a _ e _ _ _ _ _ _ n u i _ _ _ _ _ x y _ =>
  let f := if left then x else y
  all a fun j => eq (app f (two u (two n j i) i)) (app f (two u e i))

theorem matchChecked : Every .empty (matchTerm 0) (matchType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem tailLeftChecked : Every .empty (tailTerm true 0) (tailType true 0) :=
  validate (by unfold accepts; decide +kernel)
theorem tailRightChecked : Every .empty (tailTerm false 0) (tailType false 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.CutComposition
