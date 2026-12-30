import FlatParameters.RhoLabels

/-! Evaluate the displayed first edge in the actual sum of the family over the base. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Family
open Triangular (F familyOn)
open Squares (A X stage)
def boundaryEnv (Γ : Env) (n : Nat) := (stage Γ n).bind (boundary 5)
def z := F
def f := fst z
def y := snd z
def d := familyOn A f
def i := free 6

variable (Γ : Env) (n : Nat)
theorem zTyped : Judges (boundaryEnv Γ n) (z 6) (boundary 6) := Judges.here
theorem fTyped : Judges (boundaryEnv Γ n) (f 6) (Triangle.shape.fn (X 6)) :=
  (zTyped Γ n).fst
theorem dTyped : Judges (boundaryEnv Γ n) (d 6) (Triangular.diagram 0) :=
  by
    let Δ := boundaryEnv Γ n
    have t := (aTyped Γ n).wkFn (boundary 5)
    have v := (((t.wkFn (I 0)).wkFn (I 0)).wkFn Triangular.order).applyFn
      (((((fTyped Γ n).wkFn (I 0)).wkFn (I 0)).wkFn Triangular.order).applyFn
        (Triangular.pointTyped Δ))
    exact .lam (.basic .interval) (.lam (.basic .interval) (.lam (Triangular.orderTyped Δ) v))
theorem bAt : Judges (boundaryEnv Γ n) (Faces.B d 6) (.univ 0) :=
  (Faces.bTyped (boundaryEnv Γ n)).inst (dTyped Γ n)
theorem yTyped : Judges (boundaryEnv Γ n) (y 6) (Faces.B d 6) :=
  (zTyped Γ n).snd.conv (bAt Γ n) .beta

theorem edgePoint (Γ : Env) :
    Judges (Γ.bind (I 0)) (TT.triangleAt (free 0) lo (app low (free 0)) 1) Triangle.shape :=
  ofOld (g:=[I 0]) (TT.checked 85 (by decide +kernel)) (Extends.empty.bind _)
theorem edgeTyped : Judges (stage Γ n) (edge 5) (arr boundary arrows 5) := by
  let Δ := boundaryEnv Γ n
  have h : Judges (Δ.bind (I 0)) (baseEdge f i 7) (X 7) :=
    ((fTyped Γ n).wkFn (I 0)).applyFn (edgePoint Δ)
  have t := (((aTyped Γ n).wkFn (boundary 5)).wkFn (I 0)).applyFn h
  have p := (((yTyped Γ n).fst).wk (I 0)).app Judges.here
  have v := p.conv t ((conversion _ _ 55).get (by decide +kernel)).down
  have l := ((totalTyped Γ n).wk (boundary 5)).wk (I 0)
  exact .lam (boundaryTyped Γ n) (.lam (.basic .interval) (.pack l h v))

end Family
end RSTT.FlatParameters.Derivation.Promotion.Rho
