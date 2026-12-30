import FlatParameters.MatchingInversion

/-! Any simplex point at height zero is equal to the
canonical point on the side. The comparison includes the order
witness. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open ShortEdges (Frame setup applyFrame)

def base (d : Frame) (x : Form) := Horn.atPoint d.i d.m x d.b (app d.v x)
def zero (d : Frame) (z : Form) := eq (fst (snd z)) d.b
def boundary (d : Frame) := lam d.source fun z => arr (zero d z) (eq (base d (fst z)) z)
def origin (d : Frame) := maps d.source (boundary d)

def coordinates := setup lam fun d => lam d.i fun i => lam d.i fun j =>
  lam (Horn.ord d.m j i) fun u => lam (eq j d.b) fun p =>
    let m := lam d.i fun y => all (Horn.ord d.m y i) fun v =>
      eq (base d i) (Horn.atPoint d.i d.m i y v)
    let w := lam (Horn.ord d.m d.b i) fun v =>
      ap (lam (Horn.ord d.m d.b i) (Horn.atPoint d.i d.m i d.b))
        (four d.r d.b i (app d.v i) v)
    app (carry 0 d.i m d.b w j (back 0 d.i j d.b p)) u
def coordinatesType := setup all fun d => Relative.inCoordinates d.i d.m (boundary d)
theorem coordinatesChecked : Every .empty (coordinates 0) (coordinatesType 0) :=
  validate (by unfold accepts; decide +kernel)

def originTerm := lam Relative.splitRule fun unc => lam coordinatesType fun h =>
  setup lam fun d => fst (four unc d.i d.m (boundary d) (applyFrame h d))
def originType := setup all origin
def originArgs := arr Relative.splitRule (arr coordinatesType originType)
theorem originChecked : Every .empty (originTerm 0) (originArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def originOp := evaluate (originTerm 0) Relative.splitScript.read (coordinates 0)
theorem originReady : Every .empty originOp (originType 0) :=
  (originChecked.app Relative.splitChecked).app coordinatesChecked

def markedAt (d : Frame) (p : Form) := all d.source fun z => arr (zero d z) (app p z)
def markedSide (d : Frame) (p : Form) := all d.i fun i => app p (base d i)
def run (d : Frame) (p : Form) := lam (markedAt d p) fun h => lam d.i fun i =>
  two h (base d i) (refl d.b)

end RSTT.FlatParameters.Derivation.Matching
