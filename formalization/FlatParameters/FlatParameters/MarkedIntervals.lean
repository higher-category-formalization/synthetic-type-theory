import FlatParameters.GraphBoundary
import FlatParameters.FinishData
import FlatParameters.CoherentRealization

/-! The first three fields in the realization criterion, specialized
to the literal local boundary. The last field consists of the return
triangles for opposite edges with the prescribed realizations. -/
namespace RSTT.FlatParameters.Realization
open TT Derivation
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000

def initialGraph := evaluate (evaluate (evaluate (evaluate (evaluate (evaluate
  (shift 0 Segment.obtainProof.read) I (.basic .meet)) (.basic .lo) (.basic .hi))
  (.basic .botLe) (.basic .leTop)) (.basic .leSelf) (.basic .orderUnique))
  (.basic .meetComm) (.basic .meetAssoc)) (.var 3) (.var 0)

def sectionAt := LocalSelection.code LocalSelection.sections
def p0 := LocalSelection.code LocalSelection.evaluateAtZero
def pt := Script.free 3
def space := Script.fiberT sectionAt p0 pt
def mapping := Inverses.marked 0 sectionAt (LocalSelection.code LocalSelection.base) p0
  (LocalSelection.code LocalSelection.triangles) (LocalSelection.code LocalSelection.restriction) pt
def graphType := (Segment.started (Triangle.symbol .interval) (Triangle.symbol .hi) space mapping 4).raw

theorem lineAt (Γ : Env) : Judges (context Γ) (.var 3) LocalSelection.edge :=
  (((Judges.here (Γ:=Γ) (a:=LocalSelection.edge)).wk Pointed.evidence).wk pointwise).wk _

theorem inputAt (Γ : Env) : Judges (context Γ) (.var 0) (.two .app (.var 3) (.basic .lo)) :=
  Judges.here (Γ:=withSegal Γ) (a:=Pointed.index.wk 0)

theorem graphTyped (Γ : Env) : Judges (context Γ) initialGraph graphType := by
  have q := Segment.finalTyped.closed 0 (context Γ)
  have p := (((q.app (.basic .interval)).app (.basic .meet)).app (.basic .lo)).app (.basic .hi)
  have r := (((p.app (.basic .botLe)).app (.basic .leTop)).app (.basic .leSelf)).app (.basic .orderUnique)
  exact (((r.app (.basic .meetComm)).app (.basic .meetAssoc)).app (lineAt Γ)).app (inputAt Γ)

end RSTT.FlatParameters.Realization
