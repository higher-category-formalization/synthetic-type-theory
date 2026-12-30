import FlatParameters.RealizationCriterion
import FlatParameters.InitialPoint

/-! Instantiate on the actual three-pushout test in the homotopy
fiber of evaluation. The return data are a remaining premise. -/
namespace RSTT.FlatParameters.Realization
open TT Derivation LocalSelection
open Form
set_option maxRecDepth 32000
set_option maxHeartbeats 6400000

def shapeArgs := evaluate
  (evaluate (evaluate (evaluate (shift 0 Inverses.criterion.read)
    (.basic .interval) (TT.simplex 0)) (.basic .unit) (TT.edge01 0))
    (TT.edge12 0) (TT.diagonal 0)) (TT.collapse 0) (.basic .hi)
def useEdge := Expr.two .app (evaluate (evaluate shapeArgs (sections 1) (base 1))
  (evaluateAtZero 1) (LocalSelection.triangles 1)) (restriction 1)

def requested (s a p t r x : Script) :=
  Inverses.tests 0 (LocalSelection.code I) (LocalSelection.code TT.simplex) (LocalSelection.code TT.edge01)
    (LocalSelection.code TT.edge12) (LocalSelection.code TT.diagonal) (LocalSelection.code hi) s a p t r x

def concluded (s p t r x : Script) := Selection.coherentPath s p (Selection.property s p t r) x

def atEdge := LocalSelection.input fun s a p t r => Script.piT a fun x =>
  Script.arr (Inverses.diagrams (LocalSelection.code I) (LocalSelection.code TT.simplex) (LocalSelection.code Push.unit)
    (LocalSelection.code TT.edge01) (LocalSelection.code TT.edge12) (LocalSelection.code TT.diagonal) (LocalSelection.code TT.collapse) (Script.fiberT s p x))
    (Script.arr (requested s a p t r x) (concluded s p t r x))

theorem applied (Γ : Env) : Judges (Γ.bind edge) useEdge atEdge := by
  let Δ := Γ.bind edge
  have e : Judges Δ (TT.simplex 0) (.univ 0) := closed (TT.checked 40 rfl) Δ
  have x : Judges Δ (TT.edge01 0) ((I 0).fn (TT.simplex 0)) := closed (TT.checked 65 rfl) Δ
  have y : Judges Δ (TT.edge12 0) ((I 0).fn (TT.simplex 0)) := closed (TT.checked 65 rfl) Δ
  have d : Judges Δ (TT.diagonal 0) ((I 0).fn (TT.simplex 0)) := closed (TT.checked 65 rfl) Δ
  have c : Judges Δ (TT.collapse 0) ((I 0).fn (Push.unit 0)) := closed (TT.checked 30 rfl) Δ
  have q := Inverses.criterionTyped.closed 0 Δ
  have v := ((q.app (.basic .interval)).app e).app (.basic .unit)
  have k := (((((v.app x).app y).app d).app c).app (.basic .hi))
  have w := ((k.app (sectionsTyped Γ)).app (baseTyped Γ)).app (evalTyped Γ)
  exact (w.app (trianglesTyped Γ)).app (restrictionTyped Γ)

def z := Script.free 2
def fields := (requested (LocalSelection.code sections) (LocalSelection.code base) (LocalSelection.code evaluateAtZero)
  (LocalSelection.code LocalSelection.triangles) (LocalSelection.code restriction) z 3).raw
def goal := (concluded (LocalSelection.code sections) (LocalSelection.code evaluateAtZero)
  (LocalSelection.code LocalSelection.triangles) (LocalSelection.code restriction) z 3).raw

def markedSpace := (Script.fiberT (LocalSelection.code LocalSelection.sections)
  (LocalSelection.code evaluateAtZero) z 3).raw
def diagrams := (Inverses.diagrams (LocalSelection.code I) (LocalSelection.code TT.simplex)
  (LocalSelection.code Push.unit) (LocalSelection.code TT.edge01) (LocalSelection.code TT.edge12)
  (LocalSelection.code TT.diagonal) (LocalSelection.code TT.collapse)
  (Script.fiberT (LocalSelection.code LocalSelection.sections)
    (LocalSelection.code evaluateAtZero) z) 3).raw

theorem spaceBeta : Conv Pointed.space markedSpace :=
  ((conversion _ _ 30).get (by decide +kernel)).down

theorem diagramsBeta :
    Conv (Push.diagrams (LocalSelection.pointed Pointed.p Pointed.x) 3) diagrams := by
  have h := convWk spaceBeta
  exact .bind (.bind (.refl _) h) (.bind (.bind (.refl _) (convWk h))
    (.bind (.bind (.refl _) (convWk (convWk h))) (.bind
      (.bind (.refl _) (convWk (convWk (convWk h)))) (.refl _))))

theorem testTyped (Γ : Env) : Judges (Pointed.context Γ) diagrams (.univ 0) :=
  ofOld (g:=[Pointed.index,Pointed.evidence,Pointed.edge]) (TT.checked 95 rfl)
    (Extends.bind (Extends.bind (Extends.bind Extends.empty _) _) _)

def useTest := evaluate ((useEdge.wk 0).wk 0) (.var 0) Pointed.compare
theorem reduceAt (Γ : Env) :
    Judges (Pointed.context Γ) useTest (fields.fn goal) := by
  have w := ((applied Γ).wk Pointed.evidence).wk Pointed.index
  have x := Judges.here (Γ:=(Γ.bind edge).bind Pointed.evidence) (a:=Pointed.index)
  exact (w.app x).app ((Pointed.comparison Γ).conv (testTyped Γ) diagramsBeta)

def result := Pointed.quantify useTest
def resultType := Expr.bind .pi edge (.bind .pi Pointed.evidence
  (.bind .pi Pointed.index (fields.fn goal)))

theorem resultTyped (Γ : Env) : Judges Γ result resultType :=
  .lam (edgeTyped Γ) (.lam (Pointed.evidenceTyped Γ) (.lam (Pointed.indexTyped Γ) (reduceAt Γ)))

end RSTT.FlatParameters.Realization
