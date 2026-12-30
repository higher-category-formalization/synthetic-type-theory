import FlatParameters.SortTransfer
namespace RSTT.FlatParameters.Triangle
open TT
set_option maxHeartbeats 1200000
variable {Γ : Env} {x h p : Expr}

def U := Expr.univ 0
def testType := (shape.fn U).fn U
def restricted (h u : Expr) := Expr.bind .lam shape
  (.two .app (h.wk 0) (evaluate (u.wk 0)
    (.two .app row (.var 0)) (.two .app column (.var 0))))

def fromSquares (x h p : Expr) :=
  Expr.bind .pi x.power.power (.two .app (p.wk 0) (restricted (h.wk 0) (.var 0)))
def allTriangles (x h p : Expr) :=
  Expr.bind .pi (shape.fn x) (.two .app (p.wk 0) (after shape (h.wk 0) (.var 0)))
def criterion (x h p : Expr) := (fromSquares x h p).fn (allTriangles x h p)
def withTest (x h : Expr) := Expr.bind .pi testType (criterion (x.wk 0) (h.wk 0) (.var 0))
def withFamily (x : Expr) := Expr.bind .pi (x.fn U) (withTest (x.wk 0) (.var 0))

theorem sub_shape (s : Sub) : sub s shape = shape := constSub s (shapeTyped .empty)
theorem sub_testType (s : Sub) : sub s testType = testType := by
  simp only [testType,sub_fn,sub_shape,U,sub]

theorem sub_restricted (s : Sub) (h u : Expr) :
    sub s (restricted h u) = restricted (sub s h) (sub s u) := by
  simp only [restricted,sub,sub_shape,sub_wk,evaluate,constSub _ (rowTyped .empty),
    constSub _ (columnTyped .empty)]; rfl

theorem sub_fromSquares (s : Sub) (x h p : Expr) :
    sub s (fromSquares x h p) = fromSquares (sub s x) (sub s h) (sub s p) := by
  simp only [fromSquares,sub,sub_wk,sub_restricted,Expr.power,sub_fn]; rfl

theorem sub_allTriangles (s : Sub) (x h p : Expr) :
    sub s (allTriangles x h p) = allTriangles (sub s x) (sub s h) (sub s p) := by
  simp only [allTriangles,sub,sub_fn,sub_shape,sub_after,sub_wk]; rfl

theorem sub_criterion (s : Sub) (x h p : Expr) :
    sub s (criterion x h p) = criterion (sub s x) (sub s h) (sub s p) := by
  simp only [criterion,sub_fn,sub_fromSquares,sub_allTriangles]

theorem sub_withTest (s : Sub) (x h : Expr) :
    sub s (withTest x h) = withTest (sub s x) (sub s h) := by
  simp only [withTest,sub,sub_testType,sub_criterion,sub_wk]; rfl

theorem sub_withFamily (s : Sub) (x : Expr) :
    sub s (withFamily x) = withFamily (sub s x) := by
  simp only [withFamily,sub,sub_fn,U,sub_withTest,sub_wk]; rfl

def extend (x h p : Expr) := evaluate (.two .app tested x) h p

theorem extendTyped (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn U))
    (hp : Judges Γ p testType) : Judges Γ (extend x h p) (criterion x h p) := by
  have t : Judges Γ tested (.bind .pi (.univ 1) (withFamily (.var 0))) := testedTyped Γ
  have u := t.app hx
  rw [← sub_replace,sub_withFamily] at u
  change Judges Γ _ (withFamily x) at u
  have v := u.app hh
  rw [← sub_replace,sub_withTest,sub_replace,Expr.sub_wk] at v
  change Judges Γ _ (withTest x h) at v
  have w := v.app hp
  rw [← sub_replace,sub_criterion] at w
  simp only [sub_replace,Expr.sub_wk] at w
  exact w

end RSTT.FlatParameters.Triangle
