import FlatParameters.EdgeAtLine
import FlatParameters.MarkedWiring

/-! Translate the line criterion to the actual local-edge predicate
using marked diagonal restriction. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

open Matching (iffT)
open Promotion.DiagramTest (P pTyped)
def preds (i : Form) := all (arrow i) fun d => arr (rows i d) (U 0)
def toMark (i o m r p : Form) := all (arrow i) fun d => all (rows i d) fun t =>
  arr (two p d t) (markedTest i o m r d t)
def fromMark (i o m r p : Form) := all (arrow i) fun d => all (rows i d) fun t =>
  arr (markedTest i o m r d t) (two p d t)
def atHeightTest (i o m r : Form) := all (arrow i) fun d => all (rows i d) fun t =>
  iffT (markedTest i o m r d t) (lineTest i o m r d t)
def recognized (i o m r p : Form) := all (arrow i) fun d => all (rows i d) fun t =>
  iffT (two p d t) (lineTest i o m r d t)
def combineIff := all (U 0) fun a => all (U 0) fun b => all (U 0) fun c =>
  arr (arr a b) (arr (arr b a) (arr (iffT b c) (iffT a c)))
def combineBody := lam (U 0) fun a => lam (U 0) fun b => lam (U 0) fun c =>
  lam (arr a b) fun f => lam (arr b a) fun g => lam (iffT b c) fun e =>
    pair (iffT a c) (lam a fun x => app (fst e) (app f x))
      (lam c fun y => app g (app (snd e) y))
theorem combineChecked : Every .empty (combineBody 0) (combineIff 0) :=
  validate (by unfold accepts; decide +kernel)

def recognition := lam combineIff fun link =>
  lam (U 0) fun i => lam i fun o => lam (GluingHorn.op i) fun m => lam (bound i m) fun r =>
  lam (preds i) fun p => lam (toMark i o m r p) fun f =>
  lam (fromMark i o m r p) fun g => lam (atHeightTest i o m r) fun k =>
  lam (arrow i) fun d => lam (rows i d) fun t =>
    six link (two p d t) (markedTest i o m r d t) (lineTest i o m r d t)
      (two f d t) (two g d t) (two k d t)
def recognitionType := all (U 0) fun i => all i fun o => all (GluingHorn.op i) fun m =>
  all (bound i m) fun r => all (preds i) fun p =>
  arr (toMark i o m r p) (arr (fromMark i o m r p)
    (arr (atHeightTest i o m r) (recognized i o m r p)))
theorem recognitionChecked : Every .empty (recognition 0) (arr combineIff recognitionType 0) :=
  validate (by unfold accepts; decide +kernel)

open Matching (env)
theorem toMarkTyped (Γ : Env) :
    Judges Γ RelativeGluing.diagonalOp (toMark I lo meet self P 0) := by
  have a := ((pTyped (env Γ)).app (Matching.aVar Γ)).app (Matching.fVar Γ)
  have h : Judges Γ (toMark I lo meet self P 0) (.univ 1) :=
    .pi (LocalSelection.edgeTyped Γ) (.pi (LocalSelection.sectionsTyped Γ) (a.fn (Matching.testSort Γ)))
  exact (RelativeGluing.diagonalRuleTyped Γ).conv h
    (.bind (.refl _) (.bind (.refl _) (.bind MarkedRows.localBeta (.refl _))))
theorem fromMarkTyped (Γ : Env) :
    Judges Γ RelativeGluing.localOp (fromMark I lo meet self P 0) := by
  have a := ((pTyped (env Γ)).app (Matching.aVar Γ)).app (Matching.fVar Γ)
  have h : Judges Γ (fromMark I lo meet self P 0) (.univ 1) :=
    .pi (LocalSelection.edgeTyped Γ) (.pi (LocalSelection.sectionsTyped Γ) ((Matching.testSort Γ).fn a))
  exact (RelativeGluing.localRuleTyped Γ).conv h
    (.bind (.refl _) (.bind (.refl _) (.bind (.refl _) (convWk MarkedRows.localBeta))))
def recognizeOp := evaluate (evaluate (evaluate (evaluate (.two .app (recognition 0) (combineBody 0))
  (I 0) (lo 0)) (meet 0) (self 0)) (P 0) RelativeGluing.diagonalOp) RelativeGluing.localOp lineOp
theorem recognizeTyped (Γ : Env) : Judges Γ recognizeOp (recognized I lo meet self P 0) := by
  have h : Judges Γ (.two .app (recognition 0) (combineBody 0)) (recognitionType 0) :=
    (recognitionChecked.app combineChecked).closed 0 Γ
  have f := (((h.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)).app (.basic .leSelf)
  exact (((f.app (pTyped Γ)).app (toMarkTyped Γ)).app (fromMarkTyped Γ)).app (criterionTyped Γ)

end RSTT.FlatParameters.Derivation.EdgeComposition
