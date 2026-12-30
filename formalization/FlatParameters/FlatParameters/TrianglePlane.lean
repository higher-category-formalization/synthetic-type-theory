import FlatParameters.TriangleCocartesian

/-! A proof of fixed-side restriction on the square yields the intrinsic test for its triangle. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Triangular
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def D := free 0
def input := FixedHorn.allFixed D
def restricted := restrictSquare I meet
def active (d : Form) := app code (restricted d)
def intervalGoal := all (domain I) fun d => all (arr (Extension.sideType I lo d) (U 0))
  (goalAt probes I lo meet low same uniq d)

def originalAt := testAt probes I lo meet low same uniq (restricted D) (Extension.Q D)

theorem labelsBeta : Conv (Extension.Q D 1) (localSide (restricted D) 1) :=
  by
    have c : Conv (bottom I lo D 1) (base I lo low (restricted D) 1) :=
      ((conversion _ _ 28).get (by decide +kernel)).down
    exact convSub (s:=replaceAt 0 (bottom I lo D 1)) (t:=replaceAt 0 (base I lo low (restricted D) 1))
      (by intro i; cases i with
          | zero => exact c
          | succ i => exact .refl _)
      (lam (TT.dsections D) (TT.localEdge D) 1)
theorem pointAt : Conv (marked lo meet low same uniq D 1) (prescribed D 1) :=
  ((conversion _ _ 48).get (by decide +kernel)).down
theorem pointBeta : Conv (marked lo meet low same uniq (restricted D) 1) (prescribed (restricted D) 1) :=
  pointAt.subst (replaceAt 0 (restricted D 1))
theorem codeBeta : Conv (originalAt 1) (condition (restricted D) 1) :=
  .two (.two (.refl _) labelsBeta) pointBeta
theorem activeBeta : Conv (originalAt 1) (active D 1) := codeBeta.trans (.symm .beta)

theorem restrictionTyped (Γ : Env) : Judges (Γ.bind Input.d) (restricted D 1) (diagram 0) :=
  ofOld (g:=[Input.d]) (TT.checked 90 (by decide +kernel)) (Extends.empty.bind _)
theorem intervalTyped (Γ : Env) : Judges Γ (onTriangles (changeOp 0)) (intervalGoal 0) := by
  have h := converted Γ
  exact (((((h.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)).app
    (.basic .botLe)).app (.basic .leSelf)).app (.basic .orderUnique)

end RSTT.FlatParameters.Derivation.Promotion.Triangular
