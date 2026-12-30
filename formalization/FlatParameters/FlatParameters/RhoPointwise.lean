import FlatParameters.RhoFirstEdge

/-! Read the local hypothesis on an arrow of the sum, then contract the requested fiber of the individual map. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Family
open Squares (stage)
def atEdge := app isLocal (app edge z)
def sideEvidence := app (Triangular.localSide d) (lam I (app (fst y)))
def needed := contr (Form.fiber (app P f) (app K f) y)
def supplied := contr (Form.fiber (Faces.T d) (Faces.R d) y)
def call := evaluate (allFibers.wk 0) (f 6) (y 6)
def smallFiber (p k w : Form) :=
  Form.fiber (app p (fst w)) (app k (fst w)) (snd w)
def premise (a p q k e l : Form) :=
  all (sumSpace a q) fun w => arr (app l (app e w)) (contr (smallFiber p k w))
def target := premise triangles P Q K edge isLocal
def pointwise := Expr.bind .lam (boundary 5) call

theorem edgeBeta : Conv (sideEvidence 6) (atEdge 6) := by
  apply Conv.symm
  apply Conv.trans .beta
  refine Conv.two ?_ ?_
  · have p : Conv (overEdge (app edge z) 6) (Triangular.base I lo low d 6) :=
      ((conversion _ _ 72).get (by decide +kernel)).down
    let label := lam (TT.dsections (free 0)) (TT.localEdge (free 0))
    exact convSub (s:=replaceAt 0 (overEdge (app edge z) 6))
      (t:=replaceAt 0 (Triangular.base I lo low d 6))
      (by intro j; cases j with
          | zero => exact p
          | succ j => exact .refl _) (label 1)
  · exact ((conversion _ _ 70).get (by decide +kernel)).down

theorem fiberBeta : Conv (supplied 6) (needed 6) := by
  have h : Conv (Form.fiber (Faces.T d) (Faces.R d) y 6)
      (Form.fiber (app P f) (app K f) y 6) :=
    .bind (.symm .beta) (.two (.two (.symm .beta) (.refl _)) (.refl _))
  exact convSub (s:=replaceAt 0 (Form.fiber (Faces.T d) (Faces.R d) y 6))
    (t:=replaceAt 0 (Form.fiber (app P f) (app K f) y 6))
    (by intro j; cases j with
        | zero => exact h
        | succ j => exact .refl _) (contr (free 0) 1)

variable (Γ : Env) (n : Nat)
theorem needTyped : Judges (boundaryEnv Γ n) (needed 6) (.univ 0) := by
  have w := fTyped Γ n
  have p := ((pTyped Γ n).wk (boundary 5)).app w
  have q := ((qTyped Γ n).wk (boundary 5)).app w
  have k := ((kTyped Γ n).wk (boundary 5)).app w
  exact contractionTyped (fiberTyped p q k (zTyped Γ n).snd)

theorem callTyped : Judges (boundaryEnv Γ n) call (arr sideEvidence supplied 6) := by
  have s := ((fibersTyped Γ n).wk (boundary 5)).app (fTyped Γ n)
  exact s.app (yTyped Γ n)

theorem pointwiseTyped : Judges (stage Γ n) pointwise (target 5) := by
  have j := ((edgeTyped Γ n).wk (boundary 5)).app (zTyped Γ n)
  have w := ((predTyped Γ n).wk (boundary 5)).app j
  have e := Judges.pi w ((needTyped Γ n).wk (atEdge 6))
  exact .lam (boundaryTyped Γ n) ((callTyped Γ n).conv e (.bind edgeBeta (fiberBeta.ren Nat.succ)))

end Family
end RSTT.FlatParameters.Derivation.Promotion.Rho
