import FlatParameters.Glue36ClassifiedAssignment

/-! Expose the local-edge preservation test on an arbitrary parameter line. -/
namespace RSTT.FlatParameters.Derivation.IteratedGlue
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open RelativeGluing (Map sub_Map Product sub_Product productTyped Glue glueTyped sub_Glue)
open GlueLift (Preserves)
open Glue36.Applied (subPreserves)
open Promotion.DiagramTest (P pTyped)
variable {Γ : Env} {x y a b c f g h u v w t k z : Expr} {i j : Nat}

def I := Expr.basic .interval
def rows (a : Expr) := Expr.bind .pi I (Display.eval a)
def applied (f t : Expr) := Expr.bind .lam I (.two .app (Display.eval f) (Display.eval t))
def marks (a t : Expr) := evaluate (P 0) a t
def preservesLine (a b f : Expr) := Expr.bind .pi (rows a)
  ((marks (a.wk 0) (.var 0)).fn (marks (b.wk 0) (applied (f.wk 0) (.var 0))))
def test (a b f v : Expr) := preservesLine (after I a v) (after I b v) (after I f v)
def testAll (x a b f : Expr) := Expr.bind .pi (I.fn x)
  (test (a.wk 0) (b.wk 0) (f.wk 0) (.var 0))

theorem sub_rows (s : Sub) (a : Expr) : sub s (rows a) = rows (sub s a) := by
  simp only [rows,Display.eval,I,sub,sub_wk]; rfl
theorem sub_applied (s : Sub) (f t : Expr) :
    sub s (applied f t) = applied (sub s f) (sub s t) := by
  simp only [applied,Display.eval,I,sub,sub_wk]; rfl
theorem sub_marks (s : Sub) (a t : Expr) : sub s (marks a t) = marks (sub s a) (sub s t) := by
  simp only [marks,evaluate,sub,constSub _ (pTyped .empty)]
theorem sub_preservesLine (s : Sub) (a b f : Expr) :
    sub s (preservesLine a b f) = preservesLine (sub s a) (sub s b) (sub s f) := by
  simp only [preservesLine,sub,sub_rows,sub_fn,sub_marks,sub_applied,sub_wk]; rfl
theorem sub_test (s : Sub) (a b f v : Expr) :
    sub s (test a b f v) = test (sub s a) (sub s b) (sub s f) (sub s v) := by
  simp only [test,sub_preservesLine,sub_after,I,sub]
theorem sub_testAll (s : Sub) (x a b f : Expr) :
    sub s (testAll x a b f) = testAll (sub s x) (sub s a) (sub s b) (sub s f) := by
  simp only [testAll,sub_fn,sub,sub_test,sub_wk,I]; rfl
theorem expand (x a b f : Expr) : Preserves x a b f = testAll x a b f := by
  have h : GlueLift.preservesBody = testAll (.var 3) (.var 2) (.var 1) (.var 0) := by decide +kernel
  rw [Preserves,h,sub_testAll,sub,sub,sub,sub,GlueLift.atBase,GlueLift.atSource,GlueLift.atTarget,
    GlueLift.atMap]

theorem atLine (hu : Judges Γ u (Preserves x a b f)) (hv : Judges Γ v (I.fn x)) :
    Judges Γ (.two .app u v) (test a b f v) := by
  rw [expand] at hu
  have h := hu.app hv
  rw [← sub_replace,sub_test] at h
  simp only [sub_replace,Expr.sub_wk] at h
  exact h
end RSTT.FlatParameters.Derivation.IteratedGlue
