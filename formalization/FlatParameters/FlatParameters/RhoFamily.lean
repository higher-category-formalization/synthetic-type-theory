import FlatParameters.RhoFaceFiber

/-! The source, the marked boundary and the restriction as families over all triangles in the base. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Family
open Faces (T B R visibleAt)
open Triangular (D F context familyOn)
open Squares (A X stage)
def diagram := familyOn A F
def triangles := arr TT.simplex X
def P := lam triangles fun f => T (familyOn A f)
def Q := lam triangles fun f => B (familyOn A f)
def K := lam triangles fun f => R (familyOn A f)
def mapping (a p q : Form) := all a fun z => arr (app p z) (app q z)
def fibers := all triangles fun f => visibleAt (familyOn A f)
def fiberAt := Expr.two .app (Expr.subst 0 (diagram 6) Faces.readAt) Triangular.overTriangle
def allFibers := Expr.bind .lam Triangular.triangleInput fiberAt

variable (Γ : Env) (n : Nat)

theorem tTyped : Judges (context Γ n) (T diagram 6) (.univ 0) :=
  (Faces.tTyped (context Γ n)).inst (Triangular.familyOnTyped Γ n)
theorem bTyped : Judges (context Γ n) (B diagram 6) (.univ 0) :=
  (Faces.bTyped (context Γ n)).inst (Triangular.familyOnTyped Γ n)

theorem pTyped : Judges (stage Γ n) (P 5) (arr triangles (U 0) 5) :=
  .lam (Triangular.inputTyped Γ n) (tTyped Γ n)
theorem qTyped : Judges (stage Γ n) (Q 5) (arr triangles (U 0) 5) :=
  .lam (Triangular.inputTyped Γ n) (bTyped Γ n)

theorem kTyped : Judges (stage Γ n) (K 5) (mapping triangles P Q 5) := by
  have x := Triangular.feature Γ n
  have t := ((pTyped Γ n).wk Triangular.triangleInput).app x
  have b := ((qTyped Γ n).wk Triangular.triangleInput).app x
  have y := Judges.pi t (b.wk (app P F 6))
  have h : Judges (context Γ n) (R diagram 6) (arr (T diagram) (B diagram) 6) :=
    (Faces.rTyped (context Γ n)).inst (Triangular.familyOnTyped Γ n)
  exact .lam (Triangular.inputTyped Γ n) (h.conv y (.bind (.symm .beta) (.symm .beta)))

theorem fibersTyped : Judges (stage Γ n) allFibers (fibers 5) := by
  let Δ := context Γ n
  have e : Expr.subst 0 (familyOn A F 6) (Faces.finalClaim 1) =
      (Triangular.intrinsic diagram 6).fn (visibleAt diagram 6) := by decide +kernel
  have q := (Faces.convertTyped Δ).inst (Triangular.familyOnTyped Γ n)
  rw [e] at q
  have z := (Triangular.overTriangleTyped Γ n).conv
    (Triangular.intrinsicTyped Γ n) Triangular.intrinsicBeta
  exact .lam (Triangular.inputTyped Γ n) (q.applyFn (b:=visibleAt diagram 6) z)

end Family
end RSTT.FlatParameters.Derivation.Promotion.Rho
