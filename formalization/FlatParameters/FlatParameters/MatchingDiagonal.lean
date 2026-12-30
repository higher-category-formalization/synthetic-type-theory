import FlatParameters.MatchingComparison

/-! Convert the marked restriction to the exact dependent orthogonality test and compose with the fixed-edge criterion. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open FixedEdge (A Y)
open RelativeGluing (diagonalTest)

def opp (a f g : Expr) := Expr.bind .lam a
  (.two .app (g.wk 0) (.two .app (f.wk 0) (.var 0)))
theorem oppTyped {Γ : Env} {a b c f g : Expr} (ha : Judges Γ a (.univ 0))
    (hf : Judges Γ f (a.fn b)) (hg : Judges Γ g (b.fn c)) : Judges Γ (opp a f g) (a.fn c) :=
  .lam ha ((hg.wkFn a).applyFn ((hf.wkFn a).applyFn .here))

theorem forward {Γ : Env} {a b x : Expr} (h : Judges Γ x (result a b)) :
    Judges Γ (.one .fst x) (a.fn b) := .fst h
theorem reverse {Γ : Env} {a b x : Expr} (h : Judges Γ x (result a b)) :
    Judges Γ (.one .snd x) (b.fn a) := by
  have u := h.snd
  rw [Expr.sub_wk] at u
  exact u

def localResult := TT.localEdge A Y 2
def testResult := diagonalTest A Y 2

theorem matchSort (Γ : Env) : Judges (env Γ) diagonalResult (.univ 0) :=
  invertibleTyped (xTyped Γ) (zTyped Γ) (rTyped Γ)
theorem testSort (Γ : Env) : Judges (env Γ) testResult (.univ 0) :=
  checkedHere (x:=RelativeGluing.orth model.i model.source (diag model self) (plane model fam sec) 8)
    (t:=.univ 0) Γ (by unfold valid; decide +kernel)

theorem testBeta : Conv diagonalResult testResult :=
  ((conversion _ _ 65).get (by decide +kernel)).down
def toTest := opp localResult (opp localResult (withAF FixedEdge.fixedOp) (.one .fst firstOp))
  (.one .snd secondOp)
def fromTest := opp diagonalResult (opp diagonalResult (.one .fst secondOp) (.one .snd firstOp))
  (withAF FixedEdge.localOp)
theorem start (Γ : Env) : Judges (env Γ) (withAF FixedEdge.fixedOp) (localResult.fn fixedResult) :=
  ((FixedEdge.fixedTyped (env Γ)).app (aVar Γ)).app (fVar Γ)
theorem finish (Γ : Env) : Judges (env Γ) (withAF FixedEdge.localOp) (fixedResult.fn localResult) :=
  ((FixedEdge.localTyped (env Γ)).app (aVar Γ)).app (fVar Γ)

theorem toTestTyped (Γ : Env) : Judges (env Γ) toTest (localResult.fn testResult) := by
  have h := FixedEdge.locTyped Γ
  have i := oppTyped h (start Γ) (forward (firstTyped Γ))
  exact (oppTyped h i (reverse (secondTyped Γ))).conv (h.fn (testSort Γ))
    (.bind (.refl _) (convWk testBeta))
theorem fromTestTyped (Γ : Env) : Judges (env Γ) fromTest (testResult.fn localResult) := by
  have h := matchSort Γ
  have i := oppTyped h (forward (secondTyped Γ)) (reverse (firstTyped Γ))
  exact (oppTyped h i (finish Γ)).conv ((testSort Γ).fn (FixedEdge.locTyped Γ))
    (.bind testBeta (.refl _))

end RSTT.FlatParameters.Derivation.Matching

namespace RSTT.FlatParameters.Derivation.RelativeGluing
open TT Matching
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def diagonalOp := Expr.bind .lam LocalSelection.edge
  (.bind .lam (LocalSelection.sections 1) toTest)
def localOp := Expr.bind .lam LocalSelection.edge
  (.bind .lam (LocalSelection.sections 1) fromTest)
theorem diagonalRuleTyped (Γ : Env) : Judges Γ diagonalOp (diagonalRule 0) :=
  .lam (LocalSelection.edgeTyped Γ) (.lam (LocalSelection.sectionsTyped Γ) (toTestTyped Γ))
theorem localRuleTyped (Γ : Env) : Judges Γ localOp (localRule 0) :=
  .lam (LocalSelection.edgeTyped Γ) (.lam (LocalSelection.sectionsTyped Γ) (fromTestTyped Γ))

end RSTT.FlatParameters.Derivation.RelativeGluing
