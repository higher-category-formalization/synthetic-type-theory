import FlatParameters.TriangleTestTransfer
import FlatParameters.IntervalSorting

/-! Realize the curried comparison by the interval sorting retraction. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Triangular
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def arrange : Form := fun _ => Triangle.ordering
def triangle := lam I fun i => lam I fun j => lam (le j i) (TT.triangleAt i j)
def shapeMap := faces I meet TT.simplex
def restrictionAt := restriction I meet arrange
def agrees := Interpolation.equalOn I meet triangle restrictionAt
def point := TT.triangleAt (free 0) (free 1) (free 2)
def order := le (free 1) (free 0) 2
def space (Γ : Env) := ((Γ.bind (I 0)).bind (I 0)).bind order

theorem triangleTyped (Γ : Env) : Judges Γ (triangle 0) (shapeMap 0) :=
  ofOld (g:=[]) (TT.checked 75 (by decide +kernel)) Extends.empty
theorem orderTyped (Γ : Env) : Judges ((Γ.bind (I 0)).bind (I 0)) order (.univ 0) :=
  ofOld (g:=[I 0,I 0]) (TT.checked 65 (by decide +kernel)) (Extends.bind (Extends.empty.bind _) _)
theorem pointTyped (Γ : Env) : Judges (space Γ) (point 3) Triangle.shape :=
  ofOld (g:=[order,I 0,I 0]) (TT.checked 85 (by decide +kernel))
    (Extends.bind (Extends.bind (Extends.empty.bind _) _) _)

def atPoint := Expr.two .app Triangle.retraction (point 3)
def retract := Expr.bind .lam (I 0) (.bind .lam (I 0) (.bind .lam order atPoint))

theorem retractTyped (Γ : Env) : Judges Γ retract (agrees 0) := by
  let Δ := space Γ
  have w := (Triangle.retractionTyped Δ).app (pointTyped Γ)
  have x := Judges.here (Γ:=Γ) (a:=I 0)
  have y := Judges.here (Γ:=Γ.bind (I 0)) (a:=I 0)
  have i := (x.wk (I 0)).wk order
  have j := y.wk order
  have k := Judges.here (Γ:=(Γ.bind (I 0)).bind (I 0)) (a:=order)
  have l := (((triangleTyped Δ).app i).app j).app k
  have v : Judges Δ (three restrictionAt (free 0) (free 1) (free 2) 3) Triangle.shape := by
    have z : Judges ((Δ.bind (I 0)).bind (I 0)) (le (free 4) (free 3) 5) (.univ 0) :=
      orderTyped Δ
    have a := (Triangle.orderingTyped (((Δ.bind (I 0)).bind (I 0)).bind (le (free 4) (free 3) 5)))
    have b := (a.applyFn (((Judges.here (Γ:=Δ) (a:=I 0)).wk _).wk _)).applyFn (Judges.here.wk _)
    have c := Judges.lam (.basic .interval) (.lam (.basic .interval) (.lam z b))
    exact ((c.app i).app j).app k
  have e := Judges.ident (Triangle.shapeTyped Δ) l v
  exact .lam (.basic .interval) (.lam (.basic .interval) (.lam (orderTyped Γ)
    (w.conv e ((conversion _ _ 80).get (by decide +kernel)).down)))

end RSTT.FlatParameters.Derivation.Promotion.Triangular
