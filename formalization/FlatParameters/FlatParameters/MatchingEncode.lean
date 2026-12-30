import FlatParameters.MatchingTest
import FlatParameters.MatchingSide
import FlatParameters.MatchingCurry

/-! From marked values on the simplex to a curried triangle
with pointwise identifications along its lower edge. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open ShortEdges (Frame setup applyFrame)
def labelFamily (d : Frame) (a f : Form) := lam d.source fun z =>
  lam (app a (fst z)) fun v => arr (zero d z) (eq v (app f (fst z)))
def equations (d : Frame) (f t : Form) := lam d.source fun z =>
  eq (app t z) (app f (fst z))
def markFamily (d : Frame) (a f : Form) := lam (d.triangles a) fun t =>
  Relative.links d.i (d.first t) f

def encode := lam readGoal fun convert => lam sideType fun use => lam curryType fun c =>
  familyParams lam fun d a f =>
    let project := curryMap d a
    let compare := lam (d.full a) fun t => run d (equations d f t)
    let ready := lam (d.full a) fun t => app (applyFrame use d) (equations d f t)
    let collect := six convert d.source (d.family a) (labelFamily d a f)
      (d.triangles a) (markFamily d a f) project
    three collect compare (app (applyFrame c d) a) ready
def encodeType := familyParams all fun d a f =>
  isEquiv (sectionsOf d a f) (tagged d a f) (taggedMap d a f)
def encodeArgs := arr readGoal (arr sideType (arr curryType encodeType))
theorem encodeChecked : Every .empty (encode 0) (encodeArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def encodeOp := Expr.two .app (evaluate (encode 0) readOp sideOp) curryOp
theorem encodeTyped (Γ : Env) : Judges Γ encodeOp (encodeType 0) := by
  have k : Judges Γ (encode 0) (encodeArgs 0) := encodeChecked.closed 0 Γ
  exact ((k.app (readTyped Γ)).app (sideTyped Γ)).app (curryTyped Γ)

end RSTT.FlatParameters.Derivation.Matching
