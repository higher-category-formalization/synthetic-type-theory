import FlatParameters.TriangleCorner

/-! The two face sections, the dependent common-vertex path and the restriction over the given bottom edge. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Triangular
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def diagrams (i m : Form) := all i fun x => all i fun y => arr (ord m y x) (U 0)
def sections (i m d : Form) := all i fun x => all i fun y => all (ord m y x) (three d x y)
def base (i b v d : Form) := lam i fun x => three d x b (app v x)
def across (i r d : Form) := lam i fun x => three d x x (app r x)
def corner (b m v r d : Form) :=
  matching (ord m b b) (two d b b) (app v b) (app r b)
def marked (b m v r h d : Form) :=
  let l := app v b
  let z := app r b
  compare (ord m b b) (two d b b) l z (four h b b l z)

def data (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun i => bind i fun b => bind (op i) fun m =>
  bind (lowerBound i b m) fun v => bind (reflexive i m) fun r =>
  bind (unique i m) fun h => bind (diagrams i m) (k i b m v r h)
def markAt := data lam fun _ b m v r h d => marked b m v r h d
def markType := data all fun _ b m v r _ d => corner b m v r d

theorem markChecked : Every .empty (markAt 0) (markType 0) :=
  validate (by unfold accepts; decide +kernel)

def fixed (i b m v r d q c : Form) :=
  let s := Geometry.edge i (base i b v d)
  let g := Geometry.edge i (across i r d)
  let t := sections i m d
  let k := lam s fun f => app (fst c) (app f b)
  let l := Geometry.eval i (across i r d) b
  let set := lam t fun z => record s g k l (Geometry.side i b v z) (Geometry.diag i r z)
    (app (snd c) (two z b b))
  FixedHorn.test s g k l t set q

def labels (i b v d : Form) := arr (Geometry.edge i (base i b v d)) (U 0)
def probes := data lam fun i b m v r _ d =>
  lam (labels i b v d) fun q => lam (corner b m v r d) (fixed i b m v r d q)
def probeType := data all fun i b m v r _ d =>
  arr (labels i b v d) (arr (corner b m v r d) (U 0))

theorem probesChecked : Every .empty (probes 0) (probeType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Promotion.Triangular
