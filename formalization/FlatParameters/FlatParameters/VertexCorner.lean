import FlatParameters.VertexLink

namespace RSTT.FlatParameters.Derivation.Promotion.Vertices
open TT TT.Form TT.Induction Disjunction Horn Geometry Relative
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def read (a m f : Form) := lam (tri a m) fun z =>
  three f (fst z) (fst (snd z)) (snd (snd z))
def move (a m d : Form) := arr a (pathSystem a m d)
def restrictAtPoint (a k i j p : Form) := lam a fun y => four k y i j p
def fixedAt (a b m k i j : Form) := all (ord m j i) fun p =>
  endPaths a (restrictAtPoint a k i j p) (four k b i j p)
def lowerK (a b v k : Form) :=
  lam a fun y => lam a fun i => four k y i b (app v i)
def upperK (a e w k : Form) :=
  lam a fun y => lam a fun j => four k y e j (app w j)
def west (a b d : Form) := bottom a b d
def north (a e d : Form) := lam a fun j => two d e j
def leftK (a b e d v k p q : Form) :=
  linkResult a b e (west a b d) (lowerK a b v k) (app p (app v b)) (app q (app v e))
def rightK (a b e d w k q h : Form) :=
  linkResult a b e (north a e d) (upperK a e w k) (app q (app w b)) (app h (app w e))
def compareFiber (a b e m k : Form) :=
  Relative.equality a m (read a m (app k b)) (read a m (app k e))

def triInputs (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
       Form → Form → Form → Form → Form) :=
  frame bind fun a b e m s => bind (reflexive a m) fun t =>
  bind (lowerBound a b m) fun v => bind (upperBound a e m) fun w => bind (unique a m) fun r =>
  bind (domain a) fun d => bind (move a m d) fun z =>
  bind (fixedAt a b m z b b) fun p => bind (fixedAt a b m z e b) fun q =>
  bind (fixedAt a b m z e e) (k a b e m s t v w r d z p q)

def cornerTerm := lam congruentType fun matchPoint =>
  triInputs lam fun a b e m _ _ v w r d k p q h =>
  lam (leftK a b e d v k p q) fun l =>
  lam (rightK a b e d w k q h) fun n =>
    let f := two (curryD a m (compareFiber a b e m k)) e b
    let χ := lam (ord m b e) fun j =>
      meetPaths (two d e b) (four k b e b j) (four k e e b j) (four k b e b j)
        (two q j b) (two q j e)
    let y := app v e
    let z := app w b
    let t := six matchPoint (ord m b e) f χ y z (four r b e y z)
    four t (app (fst l) e) (app (fst n) b) (snd (snd l)) (fst (snd n))

def cornerSpec := triInputs all fun a b e m _ _ v w r d k p q h =>
  all (leftK a b e d v k p q) fun l =>
  all (rightK a b e d w k q h) fun n =>
    atCorner b e m v w r (curryD a m (compareFiber a b e m k)) (fst l) (fst n)
def cornerTermType := arr congruentType cornerSpec
theorem cornerTermChecked : Every .empty (cornerTerm 0) (cornerTermType 0) :=
  validate (by unfold accepts; decide +kernel)

def matching := Expr.two .app (cornerTerm 0) (congruent 0)
theorem matchingTyped : Every .empty matching (cornerSpec 0) :=
  cornerTermChecked.app congruentChecked

end RSTT.FlatParameters.Derivation.Promotion.Vertices
