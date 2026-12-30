import FlatParameters.PromotionMatch
import FlatParameters.HornDiagonal

namespace RSTT.FlatParameters.Derivation.Promotion.Geometry
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

def part (g k l y : Form) := Form.sum g fun w => eq (app k y) (app l w)
def edges (s g k l : Form) := Form.sum s (part g k l)
def record (s g k l y w p : Form) :=
  pair (edges s g k l) y (pair (part g k l y) w p)
def comparePath (g k l f z : Form) :=
  all g fun w => eq (app k (app f (app l w))) (app l (app z w))
def matched :=
  all (U 0) fun a => all (U 0) fun s => all (U 0) fun g =>
  all (arr s a) fun k => all (arr g a) fun l => all (arr a s) fun f =>
  arr (all a fun x => eq (app (compose a k f) x) x)
    (all (arr g g) fun z => arr (all g fun w => eq (app z w) w)
    (all (comparePath g k l f z) fun q => all a fun x => all g fun w =>
      all (eq (app k (app f x)) (app l w)) fun p =>
        eq (record s g k l (app f (app l w)) (app z w) (app q w))
          (record s g k l (app f x) w p)))

theorem matchedReady : Every .empty matchOp.read (matched 0) := matchReady

def pathSystem (i m d : Form) :=
  all i fun a => all i fun b => arr (ord m b a) (two d a b)
def bottom (i b d : Form) := lam i fun a => two d a b
def diagonal (i d : Form) := lam i fun a => two d a a
def edge (i p : Form) := all i (app p)
def eval (i p b : Form) := lam (edge i p) fun w => app w b
def frame (i b d f g p : Form) :=
  let u := bottom i b d
  let v := diagonal i d
  record (edge i u) (edge i v) (eval i u b) (eval i v b) f g p
def side (i b v t : Form) := lam i fun a => three t a b (app v a)
def diag (i r t : Form) := lam i fun a => three t a a (app r a)
def common (b v r h t : Form) :=
  ap (two t b b) (four h b b (app v b) (app r b))
def restrict (i b m v r h d : Form) :=
  lam (pathSystem i m d) fun t =>
    frame i b d (side i b v t) (diag i r t) (common b v r h t)
def op (i : Form) := arr i (arr i i)
def domain (i : Form) := arr i (arr i (U 0))

def system (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun i => bind i fun b => bind (op i) fun m =>
  bind (lowerBound i b m) fun v => bind (reflexive i m) fun r =>
  bind (unique i m) fun h => bind (domain i) (k i b m v r h)

def liftData (i m d : Form) :=
  all i fun a => all i fun b => arr (ord m b a) (arr (two d b b) (two d a b))
def returns (i d r t : Form) :=
  all i fun x => all (two d x x) fun y => eq (four t x x (app r x) y) y
def prefixAt (i b v t x : Form) := lam i fun a => four t a b (app v a) x
def canonical (i b d v t : Form) := lam (two d b b) (prefixAt i b v t)
def realize (i m t g : Form) :=
  lam i fun a => lam i fun b => lam (ord m b a) fun p => four t a b p (app g b)
def intoDiag (i m d r t : Form) :=
  lam (edge i (diagonal i d)) fun g => diag i r (realize i m t g)
def intoPath (i b m d v r h t : Form) :=
  lam (edge i (diagonal i d)) fun g => common b v r h (realize i m t g)
def vertices (b m d v r h t u : Form) :=
  lam (two d b b) fun x =>
    chain 0 (two d b b) (four t b b (app v b) x) (four t b b (app r b) x) x
      (ap (lam (ord m b b) fun p => four t b b p x) (four h b b (app v b) (app r b)))
      (two u b x)

end RSTT.FlatParameters.Derivation.Promotion.Geometry
