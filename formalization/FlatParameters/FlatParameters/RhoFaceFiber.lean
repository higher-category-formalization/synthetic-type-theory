import FlatParameters.RhoFaceTypes

/-! Apply the intrinsic theorem to the literal fiber of the two restrictions over the specified triangle. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Faces
open Triangular (diagram prescribed D)

def applied (z y w : Form) :=
  app (Triangular.predicateAt Triangular.probes I lo meet low Promotion.same uniq z y) w
def test (z y w : Form) := Triangular.fixed I lo meet low Promotion.same z y w
def βargs := Transpose.add (Transpose.add (Transpose.add (fun _ => Expr.univ 0) (D 1))
  (Triangular.localSide D 1)) (prescribed D 1)
def literal := test D (Triangular.localSide D) (prescribed D)

theorem atVariables : Conv (applied (free 0) (free 1) (free 2) 3)
    (test (free 0) (free 1) (free 2) 3) :=
  ((conversion _ _ 135).get (by decide +kernel)).down
theorem literalBeta : Conv (Triangular.intrinsic D 1) (literal 1) :=
  Conv.trans (y:=Triangular.condition D 1) .beta (atVariables.subst βargs)

def specification := all diagram fun z => all (Triangular.labels I lo low z) fun h =>
  all (Triangular.corner lo meet low Promotion.same z) fun w =>
  arr (test z h w) (visible I lo meet low Promotion.same z h w)
theorem interval (Γ : Env) : Judges Γ (onTriangles proof) (specification 0) := by
  have u : Judges Γ proof (claim 0) := ready.closed 0 Γ
  exact (((((u.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)).app
    (.basic .botLe)).app (.basic .leSelf)).app (.basic .orderUnique)

def readAt := Expr.two .app
  (evaluate (onTriangles proof) (D 1) (Triangular.localSide D 1)) (prescribed D 1)
theorem firstTyped (Γ : Env) :
    Judges (Γ.bind (diagram 0)) readAt (arr literal (visibleAt D) 1) := by
  let Δ := Γ.bind (diagram 0)
  have y : Judges Δ (D 1) (diagram 0) := Judges.here
  have e : Judges Δ (prescribed D 1) (Triangular.corner lo meet low Promotion.same D 1) :=
    (Triangular.marksTyped Δ).app y
  exact (((interval Δ).app y).app (Triangular.localTyped Γ)).app e

def finalClaim := arr (Triangular.intrinsic D) (visibleAt D)
theorem convertTyped (Γ : Env) : Judges (Γ.bind (diagram 0)) readAt (finalClaim 1) := by
  let Δ := Γ.bind (diagram 0)
  have y : Judges Δ (D 1) (diagram 0) := Judges.here
  have h : Expr.two .app (Triangular.code 0) (D 1) = Triangular.intrinsic D 1 := by decide +kernel
  have t := Eq.mp (congrArg (fun z => Judges Δ z (.univ 0)) h) ((Triangular.codeTyped Δ).app y)
  have e : (visibleAt D 1).wk 0 = visibleAt D 2 := by decide +kernel
  have u : Judges Δ (finalClaim 1) (.univ 0) := by
    have k := (visibleTyped Γ).wk (Triangular.intrinsic D 1)
    rw [e] at k
    exact .pi t k
  exact (firstTyped Γ).conv u (.bind literalBeta.symm (.refl _))

end Faces
end RSTT.FlatParameters.Derivation.Promotion.Rho
