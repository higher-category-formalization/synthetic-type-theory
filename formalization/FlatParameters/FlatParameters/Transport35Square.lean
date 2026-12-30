import FlatParameters.Transport35Map

/-! Composition on the lower triangle and cancellation on the upper triangle.
Both triangles use the same diagonal. The bottom edge is identified via
the original paths of the chosen lifts. -/

namespace RSTT.FlatParameters.Derivation.Transport35
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap rows arrow slice)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 27000
set_option maxHeartbeats 5300000

namespace Square
open GlueLift (mapType)
def horizontal (i d b : Form) := lam i fun j => two d j b
def diag (i d : Form) := lam i fun j => two d j j
def marked (m d v : Form) := two m d v
def across (i m d v b : Form) := marked m (horizontal i d b) (horizontal i v b)
def verticalAt (m d v b : Form) := marked m (app d b) (app v b)
def long (i m d v : Form) := marked m (diag i d) (diag i v)
def both (i b e m d v : Form) :=
  Form.prod
    (arr (across i m d v b) (arr (verticalAt m d v e) (long i m d v)))
    (arr (verticalAt m d v b) (arr (long i m d v) (across i m d v e)))
def grid (i d : Form) := all i fun j => rows i (app d j)
def triangles (i b e m d : Form) := all (grid i d) (both i b e m d)
def picked (i b m d : Form) := all i fun j => GlueLift.select i b (app d j) (app m (app d j))
def sweep (i h t : Form) := lam i fun j => fst (two h j (app t j))
def carryAlong (i b e m d h : Form) :=
  all (rows i (horizontal i d b)) fun t =>
    arr (marked m (horizontal i d b) t) (across i m d (sweep i h t) e)

def data (k : Disjunction.Binder) (body : Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k i fun e => k (mapType i) fun m =>
    k (arr i (arrow i)) fun d => k (triangles i b e m d) fun z =>
    k (picked i b m d) (body i b e m d z)

def rule := data all fun i b e m d _ h => carryAlong i b e m d h
def proof := lam GluingHorn.fe fun ext => data lam fun i b e m d z h =>
  let a := horizontal i d b
  lam (rows i a) fun t => lam (two m a t) fun atBottom =>
    let v := sweep i h t
    let s := horizontal i v b
    let path := five ext i a s t (lam i fun j => fst (snd (two h j (app t j))))
    let start := carry 0 (rows i a) (app m a) t atBottom s
      (Disjunction.back 0 (rows i a) s t path)
    let sides := fun j => snd (snd (two h j (app t j)))
    let diagonal := two (fst (app z v)) start (sides e)
    two (snd (app z v)) (sides b) diagonal

def args := arr GluingHorn.fe rule
theorem checked : Every .empty (proof 0) (args 0) :=
  validate (by unfold accepts; decide +kernel)
def op := Expr.two .app (proof 0) extProof.read
theorem ready : Every .empty op (rule 0) :=
  checked.app GluingHorn.feTyped
end Square
end RSTT.FlatParameters.Derivation.Transport35
