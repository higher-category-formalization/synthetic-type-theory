import FlatParameters.MarkedRead
import FlatParameters.MarkedCriterion

/-! Convert the two comparisons for the diagonal and the local cut
to the exact predicates used by the abstract assembly. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open Matching (model fam sec env)
open Promotion.DiagramTest (P pTyped)
open GluingHorn (simpleCode mapTo)
open GlueLift (zeros)
set_option maxRecDepth 42000
set_option maxHeartbeats 9800000

def fromLocal := relabel I TT.simplex row zero P test
def toLocal := recognize I TT.simplex row zero P test
def varRow := lam model.source fst
def varZero := lam model.source (Matching.zero model)

theorem rematchTyped (Γ : Env) : Judges (env Γ)
    (rematch TT.simplex row zero test FixedEdge.A FixedEdge.Y 2) (.univ 0) :=
  Matching.checkedHere (x:=rematch model.source varRow varZero varTest fam sec 8)
    (t:=.univ 0) Γ (by unfold Matching.valid; decide +kernel)

theorem localBeta : Conv Matching.localResult (two P FixedEdge.A FixedEdge.Y 2) :=
  .symm (.trans (.two .beta (.refl _)) .beta)
def expanded := matched TT.simplex zero
  (mapTo TT.simplex FixedEdge.A row) (mapTo TT.simplex FixedEdge.Y row)
theorem expandBeta : Conv (RelativeGluing.matchSlice FixedEdge.A FixedEdge.Y 2) (expanded 2) :=
  ((conversion _ _ 35).get (by decide +kernel)).down

theorem rematchBeta : Conv Matching.testResult (rematch TT.simplex row zero test FixedEdge.A FixedEdge.Y 2) := by
  have c : Conv (RelativeGluing.rows TT.simplex (RelativeGluing.matchSlice FixedEdge.A FixedEdge.Y) 2)
      (RelativeGluing.rows TT.simplex expanded 2) :=
    .bind (.refl _) (.two (convWk expandBeta) (.refl _))
  have e : Conv (RelativeGluing.slice I TT.diagonal (RelativeGluing.matchSlice FixedEdge.A FixedEdge.Y) 2)
      (RelativeGluing.slice I TT.diagonal expanded 2) :=
    .bind (.refl _) (.two (convWk expandBeta) (.refl _))
  have a : Conv Matching.testResult (RelativeGluing.orth I TT.simplex TT.diagonal expanded 2) :=
    GluingHorn.mapCongr (b:=RelativeGluing.rows I (RelativeGluing.slice I TT.diagonal
        (RelativeGluing.matchSlice FixedEdge.A FixedEdge.Y)) 2)
      (b':=RelativeGluing.rows I (RelativeGluing.slice I TT.diagonal expanded) 2)
      (f:=lam (RelativeGluing.rows TT.simplex (RelativeGluing.matchSlice FixedEdge.A FixedEdge.Y)) (RelativeGluing.slice I TT.diagonal) 2)
      (f':=lam (RelativeGluing.rows TT.simplex expanded) (RelativeGluing.slice I TT.diagonal) 2)
      c (.bind (.refl _) (.two (convWk e) (.refl _))) (.bind c (.refl _))
  exact .trans a (.symm .beta)

theorem fromLocalTyped (Γ : Env) : Judges Γ RelativeGluing.diagonalOp (fromLocal 0) := by
  have a := ((pTyped (env Γ)).app (Matching.aVar Γ)).app (Matching.fVar Γ)
  have h : Judges Γ (fromLocal 0) (.univ 1) :=
    .pi (LocalSelection.edgeTyped Γ) (.pi (LocalSelection.sectionsTyped Γ) (a.fn (rematchTyped Γ)))
  exact (RelativeGluing.diagonalRuleTyped Γ).conv h
    (.bind (.refl _) (.bind (.refl _) (.bind localBeta (convWk rematchBeta))))
theorem toLocalTyped (Γ : Env) : Judges Γ RelativeGluing.localOp (toLocal 0) := by
  have a := ((pTyped (env Γ)).app (Matching.aVar Γ)).app (Matching.fVar Γ)
  have h : Judges Γ (toLocal 0) (.univ 1) :=
    .pi (LocalSelection.edgeTyped Γ) (.pi (LocalSelection.sectionsTyped Γ) ((rematchTyped Γ).fn a))
  exact (RelativeGluing.localRuleTyped Γ).conv h
    (.bind (.refl _) (.bind (.refl _) (.bind rematchBeta (convWk localBeta))))

def cutAll (i b t u s r : Form) := all (arr i i) fun k => cut t s r (mapTo t (zeros i b k) u)
def gatesAll (i b s : Form) := all (arr i i) fun k => all i fun j =>
  arr (app (zeros i b k) j) (all (U 0) fun d => arr (app s d) (gate (app (zeros i b k) b) d))
def varSimple := lam (U 0) (GluingHorn.simple model.i model.m)
def actualCut := cutAll I lo TT.simplex row simpleCode test
def actualGates := gatesAll I lo simpleCode

def faceAt (k d : Form) := lam TT.simplex fun z => arr (eq (app k (fst z)) lo) (app d z)
def faceVia (k d : Form) := lam TT.simplex fun z =>
  arr (app (mapTo TT.simplex (zeros I lo k) row) z) (app d z)

theorem faceBeta : Conv (faceAt (free 0) (free 1) 4) (faceVia (free 0) (free 1) 4) :=
  ((conversion _ _ 35).get (by decide +kernel)).down

theorem cutBeta : Conv (RelativeGluing.diagonalCutType 0) (actualCut 0) := by
  iterate 2 apply Conv.bind (.refl _)
  refine .bind (.bind (.refl _) (.symm .beta)) (.bind (.symm .beta) ?_)
  have e : Conv (RelativeGluing.orth I TT.simplex TT.diagonal (faceAt (free 0) (free 1)) 4)
      (app test (faceAt (free 0) (free 1)) 4) := .symm .beta
  exact .trans e (.two (.refl _) faceBeta)
theorem cutTyped {Γ : Env} {v : Expr} (hv : Judges Γ v (GluingHorn.LocalCut.localUnary 0)) :
    Judges Γ (RelativeGluing.diagonalCutOp v) (actualCut 0) := by
  have h : Judges Γ (actualCut 0) (.univ 1) :=
    obtainAt (x:=cutAll model.i model.b model.source varRow varSimple varTest 6)
      (t:=.univ 1) Γ (by unfold validAt; decide +kernel)
  exact (RelativeGluing.diagonalCutTyped hv).conv h cutBeta
theorem gatesTyped {Γ : Env} {v : Expr} (hv : Judges Γ v (GluingHorn.LocalCut.localUnary 0)) :
    Judges Γ (.two .app gateOp v) (actualGates 0) := by
  have h : Judges Γ (actualGates 0) (.univ 1) :=
    obtainAt (x:=gatesAll model.i model.b varSimple 6)
      (t:=.univ 1) Γ (by unfold validAt; decide +kernel)
  exact ((gateTyped Γ).app hv).conv h ((conversion (gateRule 0) (actualGates 0) 85).get (by decide +kernel)).down

end RSTT.FlatParameters.Derivation.MarkedRows
