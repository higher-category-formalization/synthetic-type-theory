import FlatParameters.MatchingArrows
import FlatParameters.MatchingFrontRaw

/-! Compare initial marks carried by pointwise paths with initial marks carried by paths of sections. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open ShortEdges (actual)
open FixedEdge (A Y)
def rawMark (d : ShortEdges.Frame) (h a f : Form) := all (standard d a f) fun z =>
  let t := fst z
  let x := eq (app (d.first t) d.b) (app f d.b)
  let pack := lam x fun s => pair (pointed d a f) (destination d t h) (moving transportBody d h a f t s)
  let i := two (Relative.pointwise d.i a (d.first t) f) (snd z) d.b
  let j := ap (endpoint d a) (snd z)
  eq (app pack i) (app pack j)

def frontOp := withAF (inLine (evaluate (frontTerm 0) (liftPathOp 0) (transportBody 0)))
def frontResult := rawMark actual (constant .leSelf) A Y 2
def identity := Expr.bind .lam W (.var 0)
theorem identityTyped (Γ : Env) : Judges (env Γ) identity (W.fn W) :=
  .lam (FixedEdge.codomainTyped Γ) .here

theorem rawTyped (Γ : Env) : Judges (env Γ) frontOp frontResult := by
  have k := ((rawFrontChecked.app liftPathReady).app transportChecked).closed 0 (env Γ)
  have l := (((((((k.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .orderUnique)
  exact ((l.app (.basic .leSelf)).app (aVar Γ)).app (fVar Γ)

theorem frontResultBeta : Conv frontResult (commutes D u identity p q) :=
  ((conversion _ _ 80).get (by decide +kernel)).down

theorem frontTyped (Γ : Env) : Judges (env Γ) frontOp (commutes D u identity p q) :=
  (rawTyped Γ).conv (commutesSort (FixedEdge.domainTyped Γ) (FixedEdge.codomainTyped Γ)
    (uTyped Γ) (identityTyped Γ) (FixedEdge.mapTyped Γ) (qTyped Γ)) frontResultBeta

end RSTT.FlatParameters.Derivation.Matching
