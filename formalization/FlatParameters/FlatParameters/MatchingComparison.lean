import FlatParameters.MatchingFront
import FlatParameters.MatchingDiagram

/-! Both the fixed-side restriction and the marked-family restriction compare to the same intermediate test. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def markProof := withAF (inFrame markOp)
def encodeProof := withAF (inFrame encodeOp)
def pointProof := withAF (inFrame pointOp)

theorem markProofTyped (Γ : Env) : Judges (env Γ) markProof (invertible D B u) := by
  have k := markTyped (env Γ)
  have l := (((((((k.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .orderUnique)
  exact (l.app (aVar Γ)).app (fVar Γ)

theorem encodeProofTyped (Γ : Env) : Judges (env Γ) encodeProof (invertible X B v) := by
  have k := encodeTyped (env Γ)
  have l := (((((((k.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .orderUnique)
  exact (l.app (aVar Γ)).app (fVar Γ)

theorem pointProofTyped (Γ : Env) : Judges (env Γ) pointProof (invertible Z W w) := by
  have k := pointTyped (env Γ)
  have l := (((((((k.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .orderUnique)
  exact (l.app (aVar Γ)).app (fVar Γ)

def result (a b : Expr) := Products.pairOf (a.fn b) (b.fn a)
def together (a b c d l m f g i j h : Expr) :=
  let k := evaluate (evaluate (evaluate (evaluate squareOp a b) c d) l m) f g
  Expr.two .app (evaluate k i j) h
def fixedResult := invertible D W p
def sharedResult := invertible B W q
def diagonalResult := invertible X Z r
def firstOp := together D B W W u identity p q markProof (.two .app idOp W) frontOp
def secondOp := together X B Z W v w r q encodeProof pointProof diagramOp

theorem firstTyped (Γ : Env) : Judges (env Γ) firstOp (result fixedResult sharedResult) := by
  have k := squareTyped (env Γ)
  have i := FixedEdge.codomainTyped Γ
  have z := (((k.app (FixedEdge.domainTyped Γ)).app (bTyped Γ)).app i).app i
  have l := (((z.app (uTyped Γ)).app (identityTyped Γ)).app (FixedEdge.mapTyped Γ)).app (qTyped Γ)
  exact ((l.app (markProofTyped Γ)).app ((idTyped (env Γ)).app i)).app (frontTyped Γ)

theorem secondTyped (Γ : Env) : Judges (env Γ) secondOp (result diagonalResult sharedResult) := by
  have k := squareTyped (env Γ)
  have i := FixedEdge.codomainTyped Γ
  have z := (((k.app (xTyped Γ)).app (bTyped Γ)).app (zTyped Γ)).app i
  have l := (((z.app (vTyped Γ)).app (wTyped Γ)).app (rTyped Γ)).app (qTyped Γ)
  exact ((l.app (encodeProofTyped Γ)).app (pointProofTyped Γ)).app (diagramTyped Γ)

end RSTT.FlatParameters.Derivation.Matching
