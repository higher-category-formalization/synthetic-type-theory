import FlatParameters.TriangleDevice

/-! An arbitrary triangle in the base and its sorted square. The universe of the base remains independent. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Triangular
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

open Squares (X A)
def F := free 5
def triangleInput := arr TT.simplex X 5
def context (Γ : Env) (n : Nat) := (Squares.stage Γ n).bind triangleInput
def pulled := lam TT.simplex fun z => app A (app F z)
def sorted := lam I fun i => lam I fun j => app F (two arrange i j)
def Y := lam I fun i => lam I fun j => app A (two sorted i j)
def squareProof := Expr.two .app ((Expr.bind .lam Squares.plane fixedSquare).wk 0) (sorted 6)

variable (Γ : Env) (n : Nat)
theorem inputTyped : Judges (Squares.stage Γ n) triangleInput (.univ n) :=
  (Triangle.shapeTyped _).fn ((((Squares.pointTyped Γ n).wk _).wk _).wk _)

theorem feature : Judges (context Γ n) (F 6) (Triangle.shape.fn (X 6)) :=
  Judges.here (a:=triangleInput)

theorem display : Judges (context Γ n) (A 6) ((X 6).fn (.univ 0)) :=
  ((((Squares.familyTyped Γ n).wkFn _).wkFn _).wkFn _).wkFn _

theorem pulledTyped : Judges (context Γ n) (pulled 6) (small 0) :=
  .lam (Triangle.shapeTyped _)
    (((display Γ n).wkFn _).applyFn (((feature Γ n).wkFn _).applyFn Judges.here))

theorem sortedTyped : Judges (context Γ n) (sorted 6) ((X 6).power.power) := by
  let Δ := ((context Γ n).bind (I 0)).bind (I 0)
  have h := ((feature Γ n).wkFn (I 0)).wkFn (I 0)
  have p := ((Triangle.orderingTyped Δ).applyFn (Judges.here.wk (I 0))).applyFn Judges.here
  exact .lam (.basic .interval) (.lam (.basic .interval) (h.applyFn p))

theorem squareTyped : Judges (context Γ n) squareProof (active Y 6) := by
  have p := (Judges.lam (Squares.planeTyped Γ n) (fixedSquareTyped Γ n)).wk triangleInput
  have h : Expr.subst 0 (sorted 6) ((active Squares.Y 6).wk 1) = active Y 6 := by decide +kernel
  exact Eq.mp (congrArg (Judges (context Γ n) squareProof) h) (p.app (sortedTyped Γ n))

end RSTT.FlatParameters.Derivation.Promotion.Triangular
