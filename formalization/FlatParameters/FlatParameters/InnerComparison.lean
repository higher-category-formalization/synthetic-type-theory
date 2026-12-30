import FlatParameters.TestEquivalence
import FlatParameters.TriangleProp

/-! The square test and the dependent inner-horn test on all
triangles are equivalent as types in the object theory. -/
namespace RSTT.FlatParameters.Triangle
open TT Derivation
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
variable {Γ : Env} {x h : Expr}

def compared (x h : Expr) := equivType (fromSquares x h hornTest) (inner x h)
def before (x : Expr) := Expr.bind .pi (x.fn U) (compared (x.wk 0) (.var 0))
def proof := evaluate (.two .app (evaluate (evaluate Sorting.prepared I shape) row column)
  tested) hornTest propProof
def comparison (x h : Expr) := evaluate proof x h

theorem proofTyped (Γ : Env) : Judges Γ proof (.bind .pi (.univ 1) (before (.var 0))) := by
  have v := ((Sorting.preparedTyped Γ).app (.basic .interval)).app (shapeTyped Γ)
  have r := (v.app (rowTyped Γ)).app (columnTyped Γ)
  exact ((r.app (testedTyped Γ)).app (hornTestTyped Γ)).app (hornProp Γ)

theorem sub_compared (s : Sub) (x h : Expr) :
    sub s (compared x h) = compared (sub s x) (sub s h) := by
  simp only [compared,inner,sub_equivType,sub_fromSquares,sub_allTriangles,
    constSub s (hornTestTyped .empty)]

theorem sub_before (s : Sub) (x : Expr) : sub s (before x) = before (sub s x) := by
  simp only [before,sub,sub_fn,sub_compared,sub_wk,U]; rfl

theorem rawComparison (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn U)) :
    Judges Γ (comparison x h) (compared x h) := by
  have v := (proofTyped Γ).app hx
  rw [← sub_replace,sub_before] at v
  change Judges Γ _ (before x) at v
  have k := v.app hh
  rw [← sub_replace,sub_compared,sub_replace,Expr.sub_wk] at k
  exact k

theorem innerTyped (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn U)) :
    Judges Γ (inner x h) (.univ 1) := by
  have z := Judges.here (Γ:=Γ) (a:=shape.fn x)
  rw [wk_fn,Expr.closed_wk _ 0 (shapeTyped .empty).scope] at z
  have v := (shapeTyped _).after (hh.wkFn _) z
  exact .pi ((shapeTyped _).fn hx) ((hornTestTyped _).applyFn v)

theorem comparisonTyped (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn U)) :
    Judges Γ (comparison x h) (equivType (Categories.inner x h) (inner x h)) :=
  (rawComparison hx hh).conv (equivTyped (Categories.innerTyped hx hh) (innerTyped hx hh))
    (equivCongr (inputComparison _ _).symm (.refl _))

theorem sub_comparison (s : Sub) (x h : Expr) :
    sub s (comparison x h) = comparison (sub s x) (sub s h) := by
  simp only [comparison, evaluate, sub, constSub s (proofTyped .empty)]

end RSTT.FlatParameters.Triangle
