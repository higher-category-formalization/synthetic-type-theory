import FlatParameters.TriangleCornerAction

/-! Act on the restriction test at the square family, leaving all label information in place. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Triangular
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def computed (b m v r h d : Form) :=
  compare (ord m b b) (constLine (ord m b b) (two d b b)) (app v b) (app r b)
    (four h b b (app v b) (app r b))

def change := lam probeType fun test => lam onConstantsType fun comp =>
  system lam fun i b m v r h d =>
    lam (arr (Extension.sideType i b d) (U 0)) fun q =>
    let w := restrictSquare i m d
    let t := predicateAt test i b m v r h w q
    six comp (ord m b b) (two d b b) (app v b) (app r b)
      (four h b b (app v b) (app r b)) t

def fromPlane (test i b m v r h d q : Form) :=
  let w := restrictSquare i m d
  let t := predicateAt test i b m v r h w q
  arr (app t (plainMark b m v r h d)) (app t (computed b m v r h d))
def transition (test : Form) := system all fun i b m v r h d =>
  all (arr (Extension.sideType i b d) (U 0)) (fromPlane test i b m v r h d)
def changeArgs := all probeType fun test => arr onConstantsType (transition test)
theorem changeChecked : Every .empty (change 0) (changeArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def changeOp := two change probes along
theorem changeReady : Every .empty (changeOp 0) (transition probes 0) :=
  (changeChecked.app probesChecked).app alongReady

end RSTT.FlatParameters.Derivation.Promotion.Triangular
