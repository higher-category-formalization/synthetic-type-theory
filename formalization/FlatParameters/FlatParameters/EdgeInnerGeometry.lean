import FlatParameters.EdgeInnerUnion

/-! Points with first coordinate equal to the upper endpoint lie on the right edge. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition.Side
open TT TT.Form TT.Induction Disjunction
open ShortEdges (Frame setup applyFrame)
open GluingHorn (total rim orthogonal restr flatAt)
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def atEnd (d : Frame) (z : Form) := eq (fst z) d.e
def side (d : Frame) (j : Form) := Horn.atPoint d.i d.m d.e j (app d.w j)
def predicate (d : Frame) := lam d.source (atEnd d)
def face (d : Frame) := total d.source (predicate d)
def inclusion (d : Frame) (j : Form) := pair (face d) (side d j) (refl d.e)

def expected (d : Frame) := lam d.source fun z =>
  arr (atEnd d z) (eq (side d (fst (snd z))) z)
def straight (d : Frame) := all d.source (app (expected d))

def pointTerm := setup lam fun d => lam d.i fun i => lam d.i fun j =>
  lam (Horn.ord d.m j i) fun u => lam (eq i d.e) fun p =>
    let m := lam d.i fun y => all (Horn.ord d.m j y) fun v =>
      eq (side d j) (Horn.atPoint d.i d.m y j v)
    let w := lam (Horn.ord d.m j d.e) fun v =>
      ap (lam (Horn.ord d.m j d.e) (Horn.atPoint d.i d.m d.e j))
        (four d.r j d.e (app d.w j) v)
    app (carry 0 d.i m d.e w i (back 0 d.i i d.e p)) u
def pointType := setup all fun d => Relative.inCoordinates d.i d.m (expected d)
theorem pointChecked : Every .empty (pointTerm 0) (pointType 0) :=
  validate (by unfold accepts; decide +kernel)

def straightTerm := lam Relative.splitRule fun unc => lam pointType fun k =>
  setup lam fun d => fst (four unc d.i d.m (expected d) (applyFrame k d))
def straightType := setup all straight
def straightArgs := arr Relative.splitRule (arr pointType straightType)
theorem straightChecked : Every .empty (straightTerm 0) (straightArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def straightOp := evaluate (straightTerm 0) Relative.splitScript.read (pointTerm 0)
theorem straightReady : Every .empty straightOp (straightType 0) :=
  (straightChecked.app Relative.splitChecked).app pointChecked

end RSTT.FlatParameters.Derivation.EdgeComposition.Side
