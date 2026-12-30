import FlatParameters.TriangleEdgeBeta

/-! The actual test for a dependent triangle fixes a local section on the bottom edge. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Triangular
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def diagram := diagrams I meet
def localSide (d : Form) :=
  let a := base I lo low d
  lam (TT.dsections a) (TT.localEdge a)
def prescribed (d : Form) := app (six markAt I lo meet low same uniq) d
def condition (d : Form) :=
  app (predicateAt probes I lo meet low same uniq d (localSide d)) (prescribed d)
def code := lam diagram condition
def typeCode := arr diagram (U 0)
def argument := all diagram fun d => arr (labels I lo low d) (arr (corner lo meet low same d) (U 0))
def markers := all diagram fun d => corner lo meet low same d

theorem diagramTyped (Γ : Env) : Judges Γ (diagram 0) (.univ 1) :=
  ofOld (g:=[]) (TT.checked 85 (by decide +kernel)) Extends.empty

theorem localTyped (Γ : Env) :
    Judges (Γ.bind (diagram 0)) (localSide (free 0) 1) (labels I lo low (free 0) 1) :=
  ofOld (g:=[diagram 0]) (TT.checked 130 (by decide +kernel)) (Extends.empty.bind _)

theorem probesTyped (Γ : Env) : Judges Γ (onTriangles (probes 0)) (argument 0) := by
  have h : Judges Γ (probes 0) (probeType 0) := probesChecked.closed 0 Γ
  exact (((((h.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)).app
    (.basic .botLe)).app (.basic .leSelf)).app (.basic .orderUnique)

theorem marksTyped (Γ : Env) : Judges Γ (onTriangles (markAt 0)) (markers 0) := by
  have h : Judges Γ (markAt 0) (markType 0) := markChecked.closed 0 Γ
  exact (((((h.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)).app
    (.basic .botLe)).app (.basic .leSelf)).app (.basic .orderUnique)

theorem codeTyped (Γ : Env) : Judges Γ (code 0) (typeCode 0) := by
  let Δ := Γ.bind (diagram 0)
  have d := Judges.here (Γ:=Γ) (a:=diagram 0)
  have t := ((probesTyped Δ).app d).app (localTyped Γ)
  have u := (marksTyped Δ).app d
  exact .lam (diagramTyped Γ) (t.app u)

end RSTT.FlatParameters.Derivation.Promotion.Triangular
