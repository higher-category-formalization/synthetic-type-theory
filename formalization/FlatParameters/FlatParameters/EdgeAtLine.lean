import FlatParameters.EdgeCurrying
import FlatParameters.EdgeTape
import FlatParameters.MatchingDiagonal

/-! On the identity height of a line the varying parameter test is the
marked diagonal test for its section. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

open Matching (iffT)
def plane (i o m d t : Form) := lam (Horn.tri i m) fun z =>
  mark (eq (fst (snd z)) o) (app d (fst z)) (app t (fst z))
def markedTest (i o m r d t : Form) :=
  orth i (Horn.tri i m) (Horn.thin i m r) (plane i o m d t)
def lineTest (i o m r d t : Form) := test i i o m r (lam i id) d t
def lines (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun o => k (GluingHorn.op i) fun m => k (bound i m) fun r =>
  k (arrow i) fun d => k (rows i d) (body i o m r d)
def onLine := lam testRule fun k => lines lam fun i o m r d t =>
  four k i m r (plane i o m d t)
def rawLine := lines all fun i o m r d t =>
  iffT (markedTest i o m r d t) (edgeTest i m r (plane i o m d t))
def computedLine := lines all fun i o m r d t =>
  iffT (markedTest i o m r d t) (lineTest i o m r d t)

theorem onLineChecked : Every .empty (onLine 0) (arr testRule rawLine 0) :=
  validate (by unfold accepts; decide +kernel)
theorem computedLineSort : Every .empty (computedLine 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)
theorem onLineBeta : Conv (rawLine 0) (computedLine 0) := by
  iterate 6 apply Conv.bind (.refl _)
  exact ((conversion _ _ 85).get (by decide +kernel)).down
def onLineOp := Expr.two .app (onLine 0) testOp
theorem computedLineTyped (Γ : Env) : Judges Γ onLineOp (computedLine 0) := by
  have h : Judges Γ (onLine 0) (arr testRule rawLine 0) := onLineChecked.closed 0 Γ
  exact (h.app (testTyped Γ)).conv (computedLineSort.closed 0 Γ) onLineBeta

def lineOp := evaluate (evaluate onLineOp (I 0) (lo 0)) (meet 0) (self 0)
def criterionAt (d t : Form) := lineTest I lo meet self d t
def criterionRule := all (arrow I) fun d => all (rows I d) fun t =>
  iffT (RelativeGluing.diagonalTest d t) (criterionAt d t)
theorem criterionTyped (Γ : Env) : Judges Γ lineOp (criterionRule 0) :=
  ((((computedLineTyped Γ).app (.basic .interval)).app (.basic .lo)).app
    (.basic .meet)).app (.basic .leSelf)

end RSTT.FlatParameters.Derivation.EdgeComposition
