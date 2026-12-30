import FlatParameters.EdgeInnerSurface

/-! Compose the two restriction equivalences and specialize them to the actual horn. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition.Inner
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (orth rows slice)
open MarkDistribution (mark)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


def composeType := all (U 0) fun a => all (U 0) fun b => all (U 0) fun c =>
  all (arr a b) fun f => all (arr b c) fun g =>
    arr (isEquiv b c g) (arr (isEquiv a b f) (isEquiv a c (compose a g f)))
def composeTerm := lam Matching.composite fun k =>
  lam (U 0) fun a => lam (U 0) fun b => lam (U 0) fun c =>
  lam (arr a b) fun f => lam (arr b c) fun g =>
  lam (isEquiv b c g) fun p => lam (isEquiv a b f) fun q =>
    two (five k a b c f g) q p
theorem composeChecked : Every .empty (composeTerm 0) (arr Matching.composite composeType 0) :=
  validate (by unfold accepts; decide +kernel)
def composeOp := Expr.two .app (composeTerm 0) Factor.composite
theorem composeTyped (Γ : Env) : Judges Γ composeOp (composeType 0) := by
  have a : Judges Γ (composeTerm 0) (arr Matching.composite composeType 0) :=
    composeChecked.closed 0 Γ
  exact a.app (Matching.compositeReady Γ)

def faceOp := Expr.two .app (evaluate (evaluate (evaluate unionOp (T 2) (R 2)) (Q 2) (D 2))
    (s 2) (setR 2)) (setQ 2)
def onSide := Expr.two .app (.two .app (Horn.shapeArgs Side.evalOp) (.basic .orderUnique)) (M 2)
def combine := evaluate (evaluate (evaluate composeOp (X 2) (Y 2)) (Z 2) (L 2)) (U' 2) onSide
def both := after (fromFace 2) combine faceOp

theorem faceApplied (Γ : Env) : Judges (context Γ) faceOp (arr fromFace faceResult 2) := by
  have e := (unionTyped (context Γ)).app (Triangle.shapeTyped _)
  have q := (e.app (rTyped Γ)).app (qTyped Γ)
  have d : Judges (context Γ) (D 2) (arr T (U 0) 2) :=
    (Judges.here (Γ:=Γ) (a:=arr T (U 0) 0)).wk (rows T D 1)
  have w : Judges (context Γ) (s 2) (rows T D 2) := .here
  exact (((q.app d).app w).app (setRTyped Γ)).app (setQTyped Γ)
theorem onSideTyped (Γ : Env) : Judges (context Γ) onSide (evaluation 2) := by
  have t := Side.evalTyped (context Γ)
  have k := (((((((t.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .orderUnique)
  exact k.app (mTyped Γ)
theorem combineTyped (Γ : Env) : Judges (context Γ) combine (arr faceResult goal 2) := by
  have a := (((composeTyped (context Γ)).app (xTyped Γ)).app (yTyped Γ)).app (zTyped Γ)
  exact ((a.app (lTyped Γ)).app (sideTyped Γ)).app (onSideTyped Γ)

theorem finalTyped (Γ : Env) : Judges (context Γ) both (arr premise rightTest 2) := by
  have a := (rimTyped Γ).after (g:=combine) (f:=faceOp) (b:=faceResult 2) (c:=goal 2)
    (combineTyped Γ) (faceApplied Γ)
  have k : Conv (premise 2) (fromFace 2) := ((conversion _ _ 80).get (by decide +kernel)).down
  have u : Conv (goal 2) (rightTest 2) := ((conversion _ _ 80).get (by decide +kernel)).down
  exact a.conv ((premiseSorted Γ).fn (rightSorted Γ)) (.bind k.symm (convWk u))

end RSTT.FlatParameters.Derivation.EdgeComposition.Inner
