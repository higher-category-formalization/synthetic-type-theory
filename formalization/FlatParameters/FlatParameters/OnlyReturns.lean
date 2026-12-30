import FlatParameters.MarkedIntervals
import FlatParameters.RealizedTriangles

/-! Connect the interval construction to the predicate on coherent
lifts. The input left open is the pair of triangles, with the common
edge and diagonal comparisons in the pointed section type. -/
namespace RSTT.FlatParameters.Realization
open TT Derivation LocalSelection
set_option maxRecDepth 40000
set_option maxHeartbeats 8800000

def atShape := evaluate (evaluate (evaluate (shift 0 Segment.realizeProof.read)
    I (TT.simplex 0)) (TT.edge01 0) (TT.edge12 0)) (TT.diagonal 0) (.basic .hi)
def atRestriction := Expr.two .app (evaluate (evaluate atShape (sections 1) (base 1))
  (evaluateAtZero 1) (LocalSelection.triangles 1)) (restriction 1)

def shapes (k : Segment.All) := k (Triangle.symbol .interval)
  (LocalSelection.code TT.simplex) (LocalSelection.code TT.edge01)
  (LocalSelection.code TT.edge12) (LocalSelection.code TT.diagonal) (Triangle.symbol .hi)

def spine := LocalSelection.input fun s y p t r => Script.piT y fun x =>
  Script.piT (Segment.graphOf 0 (Triangle.symbol .interval) (Triangle.symbol .hi) s y p t r x) fun w =>
    Script.arr (shapes (Segment.remaining 0) s y p t r x w)
      (requested s y p t r x)

theorem atRestrictionTyped (Γ : Env) : Judges (Γ.bind edge) atRestriction spine := by
  let Δ := Γ.bind edge
  have x : Judges Δ (TT.edge01 0) (I.fn (TT.simplex 0)) := closed (TT.checked 65 rfl) Δ
  have y : Judges Δ (TT.edge12 0) (I.fn (TT.simplex 0)) := closed (TT.checked 65 rfl) Δ
  have d : Judges Δ (TT.diagonal 0) (I.fn (TT.simplex 0)) := closed (TT.checked 65 rfl) Δ
  have q := Segment.realizeTyped.closed 0 Δ
  have a := (q.app (.basic .interval)).app (Triangle.shapeTyped Δ)
  have k := (((a.app x).app y).app d).app (.basic .hi)
  have w := ((k.app (sectionsTyped Γ)).app (baseTyped Γ)).app (evalTyped Γ)
  exact (w.app (trianglesTyped Γ)).app (restrictionTyped Γ)

def onGraph := evaluate (((atRestriction.wk 0).wk 0).wk 0) (.var 0) initialGraph
def returnType := Expr.subst 0 initialGraph
  (shapes (Segment.remaining 0) sectionAt (LocalSelection.code base) p0
    (LocalSelection.code LocalSelection.triangles) (LocalSelection.code restriction) pt (Script.free 4) 5).raw

theorem onGraphTyped (Γ : Env) :
    Judges (context Γ) onGraph (returnType.fn needed) := by
  have k := (((atRestrictionTyped Γ).wk Pointed.evidence).wk pointwise).wk (Pointed.index.wk 0)
  exact (k.app (inputAt Γ)).app (graphTyped Γ)

def complete (u : Expr) := Expr.two .app onGraph u

theorem completeTyped {Γ : Env} {u : Expr} (hu : Judges (context Γ) u returnType) :
    Judges (context Γ) (complete u) needed :=
  (onGraphTyped Γ).applyFn hu

variable {Γ : Env} {x h r v u : Expr}

theorem liftsUnique (hu : Judges (context .empty) u returnType)
    (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn U))
    (hr : Judges Γ r (Categories.pointRezk x h)) (hv : Judges Γ v (Triangle.inner x h)) :
    Judges Γ (coherentProof x h (allLines (complete u) x h r v)) (Test.prop (Categories.coherent x h)) :=
  coherent (completeTyped hu) hx hh hr hv

theorem codeSubtype (hu : Judges (context .empty) u returnType) (Γ : Env) :
    Judges Γ (SubtypeTest.byPaths (forPairs (complete u))) SubtypeTest.subobject :=
  subtype (completeTyped hu) Γ

end RSTT.FlatParameters.Realization
