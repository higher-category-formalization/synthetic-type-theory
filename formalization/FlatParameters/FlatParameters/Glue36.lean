import FlatParameters.Glue36Shift
import FlatParameters.Transport35

/-! The map in Lemma 36. Split the base point before using the family over its two coordinates. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open Transport35 (vertical level selected allLines)

def supply (t : Expr) :=
  evaluate (evaluate (evaluate (evaluate t (I 0) (lo 0)) (hi 0) (.basic .join))
    (.basic .joinComm) Relative.Lattice.joinB) Relative.Lattice.joinH (.basic .intervalSet)

def incoming (x a w : Form) := Transport35.transport x a (selected x w)
def bundle (x a w : Form) :=
  family x I lo (level x a lo) (level x a hi) (incoming x a w)
def overLine (x u l : Form) := lam I fun j => pair (product x I) u (app l j)
def forward (x a w u : Form) := lam (arr I I) fun l =>
  lam (app (vertical x a u) (app l lo)) fun z =>
    app (fst (two w (overLine x u l) z)) hi

def advance (a v : Form) :=
  along I lo hi (constant .join) (constant .joinComm)
    (fun _ => Relative.Lattice.joinB) (fun _ => Relative.Lattice.joinH) a v
def shift (x a w u : Form) := advance (vertical x a u) (forward x a w u)
def agreement (x a w u : Form) :=
  two (fun _ => supply lowerOp) (vertical x a u) (forward x a w u)

def startFiber (i b a f g : Form) := lam i fun j => lam (eq b j) fun _ =>
  all (app a j) fun z => Form.fiber (app a b) f (two g j z)
def seam (i b a f g h j z : Form) :=
  lam (eq j b) fun p =>
    let point := lam (app a b) fun y => pair (Form.fiber (app a b) f (two g b y)) y (app h y)
    app (induction 0 i b (startFiber i b a f g) point j (back 0 i j b p)) z
def insert (i b e a f g h : Form) := lam i fun j => lam (app a j) fun z =>
  pair (glued (app a b) (app a e) f (eq j b)) (two g j z) (seam i b a f g h j z)
def atPoint (x a w u : Form) :=
  insert I lo hi (vertical x a u) (app (incoming x a w) u)
    (shift x a w u) (agreement x a w u)
def glue (x a w : Form) := lam (product x I) fun z n =>
  .two .split (z n) (lam x (atPoint x a w) n)
def dataAt (n : Nat) (k : Disjunction.Binder) (f : Form → Form → Form → Form) :=
  Transport35.dataAt n k fun x a => k (allLines x a) (f x a)
def gluing (n : Nat) := dataAt n lam glue
def gluingRule (n : Nat) := dataAt n all fun x a w => familyMap (product x I) a (bundle x a w)

end RSTT.FlatParameters.Derivation.Glue36
