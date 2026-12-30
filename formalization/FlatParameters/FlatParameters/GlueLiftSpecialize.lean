import FlatParameters.GlueLiftOnLines
import FlatParameters.GlueLiftAccess
import FlatParameters.GlobalRepeat
import FlatParameters.LocalPropositions

/-! Use the actual predicate of coherent local edges and the
source-preserving comparison from the proof of Lemma 31. -/
namespace RSTT.FlatParameters.Derivation.GlueLift
open TT TT.Form TT.Induction Disjunction
open Promotion.DiagramTest (P pTyped)
open GluingHorn (simpleCode)
set_option maxRecDepth 32000
set_option maxHeartbeats 5200000

def chosenLine := lam (arr I (U 0)) TT.hasLocal
def compares := lam (arr I (U 0)) LocalSelection.compared
def unpack := lam (arr I (U 0)) fun a => lam (app chosenLine a) id

def unpackType := all (arr I (U 0)) fun a => arr (app chosenLine a) (app chosenLine a)

theorem decodeTyped (Γ : Env) : Judges Γ (unpack 0) (decode I lo P chosenLine 0) := by
  have a : Judges Γ (unpack 0) (unpackType 0) := closed (TT.checked 140 (by decide +kernel)) Γ
  have t : Judges Γ (decode I lo P chosenLine 0) (.univ 1) :=
    closed (TT.checked 140 (by decide +kernel)) Γ
  exact a.conv t ((conversion _ _ 70).get (by decide +kernel)).down

theorem identifyTyped (Γ : Env) :
    Judges Γ (LocalSelection.raw Selection.sufficient) (identify I lo P compares 0) := by
  have k : Judges Γ (identify I lo P compares 0) (.univ 1) :=
    closed (TT.checked 140 (by decide +kernel)) Γ
  exact (LocalSelection.reattach Γ).conv k ((conversion _ _ 70).get (by decide +kernel)).down

def atSimple := evaluate choose Categories.simplicial RelativeGluing.simpleOp
theorem atSimpleTyped (Γ : Env) : Judges Γ atSimple (selection simpleCode 0) :=
  ((RelativeGluing.specialize chooseReady Γ).app (Categories.simplicialTyped Γ)).app
    (RelativeGluing.simpleTyped Γ)

def closedRule (n : Nat) := universal n I lo P simpleCode chosenLine compares
def parameters (n : Nat) :=
  evaluate (evaluate (evaluate (liftLines n 0) (I 0) (lo 0)) (P 0) Categories.simplicial)
    Categories.lifts LocalSelection.obligation
def useGates (n : Nat) (v : Expr) := evaluate
  (evaluate (parameters n) (unpack 0) (LocalSelection.raw Selection.sufficient)) atSimple
  (.two .app atInterval v)

theorem selectionTyped {Γ : Env} {v : Expr} {n : Nat}
    (hl : Every .empty (liftLines n 0) (lineType n 0))
    (hv : Judges Γ v (GluingHorn.LocalCut.localUnary 0)) :
    Judges Γ (useGates n v) (closedRule n 0) := by
  have a := ((RelativeGluing.specialize hl Γ).app (.basic .interval)).app (.basic .lo)
  have b := ((a.app (pTyped Γ)).app (Categories.simplicialTyped Γ)).app (Categories.liftsTyped Γ)
  have c := ((b.app (LocalSelection.obligationTyped Γ)).app (decodeTyped Γ)).app (identifyTyped Γ)
  exact (c.app (atSimpleTyped Γ)).app ((accessTyped Γ).app hv)

end RSTT.FlatParameters.Derivation.GlueLift
