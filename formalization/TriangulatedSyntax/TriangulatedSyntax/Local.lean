import TriangulatedSyntax.Shapes

/-! The local condition of LICS §3.1. The boundary includes a path
between the initial values. Its space of extensions is a homotopy fiber. -/
namespace RSTT.TT
open Form
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

def app₂ (f x y : Form) := app (app f x) y
def dsections (a : Form) := all I (app a)
def dtriangle (a : Form) :=
  all I fun i => all I fun j => arr (le j i) (app a i)
def side (t : Form) := lam I fun i => app (app₂ t i lo) (app (constant .botLe) i)
def diag (t : Form) := lam I fun i => app (app₂ t i i) (app (constant .leSelf) i)
def common (t : Form) :=
  let q := app₂ (constant .orderUnique) lo lo
  binary .ap (app₂ t lo lo)
    (app₂ q (app (constant .botLe) lo) (app (constant .leSelf) lo))
def rest (a f : Form) := sum (dsections a) fun g => eq (app f lo) (app g lo)
def boundary (a : Form) := sum (dsections a) (rest a)
def sides (a f g p : Form) := pair (boundary a) f (pair (rest a f) g p)
def toBoundary (a : Form) :=
  lam (dtriangle a) fun t => sides a (side t) (diag t) (common t)

def localEdge (a f : Form) :=
  all (dsections a) fun g => all (eq (app f lo) (app g lo)) fun p =>
    contr (fiber (dtriangle a) (toBoundary a) (sides a f g p))

def hasLocal (a : Form) :=
  all (app a lo) fun x =>
    sum (dsections a) fun f => prod (eq (app f lo) x) (localEdge a f)

def triVal (a t : Form) := app₂ a (fst t) (fst (snd t))
def innerAt (a : Form) :=
  let source := all simplex (triVal a)
  let target := all horn fun s => triVal a (fst s)
  isEquiv source target (lam source fun f => lam horn fun z => app f (fst z))

def localLifts := amazing (U 0) hasLocal
def innerLifts := amazing (U 0) (amazing (pow (U 0)) innerAt)

theorem restriction_typed :
    Has [] (lam (pow (U 0)) toBoundary 0)
      (all (pow (U 0)) (fun a => arr (dtriangle a) (boundary a)) 0) := checked 80 rfl
theorem local_typed : Has [] (lam (pow (U 0)) hasLocal 0) (arr (pow (U 0)) (U 0) 0) :=
  checked 100 rfl
theorem inner_typed :
    Has [] (lam (pow (pow (U 0))) innerAt 0) (arr (pow (pow (U 0))) (U 0) 0) :=
  checked 96 rfl

end RSTT.TT
