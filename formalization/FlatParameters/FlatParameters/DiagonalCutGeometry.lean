import FlatParameters.MatchingExtend
import FlatParameters.GluingDenseInner

/-! A simplex point with equal coordinates comes from the diagonal.
The comparison is insensitive to the choice of order proof. -/

namespace RSTT.FlatParameters.Derivation.DiagonalCut
open TT TT.Form TT.Induction Disjunction
open ShortEdges (Frame setup applyFrame)
open GluingHorn (total rim orthogonal restr flatAt cutAt predProp simpleOn)
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def params (k : Disjunction.Binder) (body : Frame → Form → Form) :=
  setup k fun d => k (Horn.reflexive d.i d.m) (body d)

def alongFrame (x : Form) (d : Frame) (h : Form) := app (applyFrame x d) h
def eqCoords (_d : Frame) (z : Form) := eq (fst (snd z)) (fst z)
def diag (d : Frame) (h i : Form) := Horn.atPoint d.i d.m i i (app h i)
def predicate (d : Frame) := lam d.source (eqCoords d)
def face (d : Frame) := total d.source (predicate d)
def inclusion (d : Frame) (h i : Form) := pair (face d) (diag d h i) (refl i)

def expected (d : Frame) (h : Form) := lam d.source fun z =>
  arr (eqCoords d z) (eq (diag d h (fst z)) z)
def straight (d : Frame) (h : Form) := all d.source (app (expected d h))

def pointTerm := params lam fun d h => lam d.i fun i => lam d.i fun j =>
  lam (Horn.ord d.m j i) fun u => lam (eq j i) fun p =>
    let m := lam d.i fun y => all (Horn.ord d.m y i) fun v =>
      eq (diag d h i) (Horn.atPoint d.i d.m i y v)
    let w := lam (Horn.ord d.m i i) fun v =>
      ap (lam (Horn.ord d.m i i) (Horn.atPoint d.i d.m i i))
        (four d.r i i (app h i) v)
    app (carry 0 d.i m i w j (back 0 d.i j i p)) u
def pointType := params all fun d h => Relative.inCoordinates d.i d.m (expected d h)
theorem pointChecked : Every .empty (pointTerm 0) (pointType 0) :=
  validate (by unfold accepts; decide +kernel)

def straightTerm := lam Relative.splitRule fun unc => lam pointType fun k =>
  params lam fun d h => fst (four unc d.i d.m (expected d h) (alongFrame k d h))
def straightType := params all straight
def straightArgs := arr Relative.splitRule (arr pointType straightType)
theorem straightChecked : Every .empty (straightTerm 0) (straightArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def straightOp := evaluate (straightTerm 0) Relative.splitScript.read (pointTerm 0)
theorem straightReady : Every .empty straightOp (straightType 0) :=
  (straightChecked.app Relative.splitChecked).app pointChecked

end RSTT.FlatParameters.Derivation.DiagonalCut
