import FlatParameters.IntervalSorting
import FlatParameters.TriangleTest
import FlatParameters.Classification

/-! The generic theorem at the actual two-simplex. -/
namespace RSTT.FlatParameters.Triangle
open TT Derivation Derivation.Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
variable {Γ : Env}

def row := Expr.bind .lam shape (first (.var 0))
def column := Expr.bind .lam shape (second (.var 0))
def restrictions := Expr.bind .pi shape (.two .ident (.var 0) (evaluate ordering
  (.two .app row (.var 0)) (.two .app column (.var 0))))

theorem topShape (Γ : Env) : Judges (Γ.bind shape) (.var 0) shape := by
  have k := Judges.here (Γ:=Γ) (a:=shape)
  rw [Expr.closed_wk _ 0 (shapeTyped .empty).scope] at k
  exact k

theorem rowTyped (Γ : Env) : Judges Γ row (shape.fn I) :=
  .lam (shapeTyped _) (.fst (topShape Γ))

theorem columnTyped (Γ : Env) : Judges Γ column (shape.fn I) :=
  .lam (shapeTyped _) (.fst (.snd (topShape Γ)))

theorem restrictedPath (Γ : Env) : Judges Γ retraction restrictions := by
  have z := topShape Γ
  have v := ((orderingTyped _).applyFn ((rowTyped _).applyFn z)).applyFn
    ((columnTyped _).applyFn z)
  exact (retractionTyped Γ).conv (.pi (shapeTyped Γ) (.ident (shapeTyped _) z v))
    (.bind (.refl _) (.two (.refl _) (.two (.two (.refl _) (.symm .beta)) (.symm .beta))))

def rowCode := Script.lam (fun _ => embed shape) Script.fst
def colCode := Script.lam (fun _ => embed shape) fun z => Script.fst (Script.snd z)
def typeOfTest := (Sorting.test 0 (symbol .interval) (fun _ => embed shape) rowCode colCode).read
def tested := Expr.two .app (evaluate (evaluate (evaluate (shift 0 (transfer 0).read)
    (shift 0 extProof.read) I) shape row) column ordering) retraction

theorem testedTyped (Γ : Env) : Judges Γ tested typeOfTest := by
  have f : Judges Γ (shift 0 (transfer 0).read)
      ((extType 0).read.fn (transferType 0).read) := transferTyped.closed 0 Γ
  have g := (f.applyFn (functionExtensionality Γ 0)).app (.basic .interval)
  have h := ((g.app (shapeTyped Γ)).app (rowTyped Γ)).app (columnTyped Γ)
  exact (h.app (orderingTyped Γ)).app (restrictedPath Γ)

end RSTT.FlatParameters.Triangle
