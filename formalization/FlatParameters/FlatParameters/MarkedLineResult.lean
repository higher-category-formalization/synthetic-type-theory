import FlatParameters.MarkedConsequences

/-! Feed the actual local-edge predicate to both consequences.
The projection argument uses the comparison of lifts, derived from
the relative inner and Rezk tests on the glued family. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open GluingHorn (simpleCode)
open Promotion.DiagramTest (P pTyped)
open GlueLift (chosenLine compares unpack)
set_option maxRecDepth 39000
set_option maxHeartbeats 10900000

def run (t : Expr) := evaluate (evaluate t (I 0) (lo 0)) (P 0) Categories.simplicial
def supplyOp (x : Expr) := Expr.two .app (run (supplyBody 0)) x
def lineLiftOp (x : Expr) := Expr.two .app
  (evaluate (run chooseOp) Categories.lifts (unpack 0)) (supplyOp x)
def linePreserveOp (x : Expr) := Expr.two .app
  (evaluate (run preserveOp) LocalSelection.obligation (LocalSelection.raw Selection.sufficient))
  (supplyOp x)

theorem wrapTyped (Γ : Env) : Judges Γ (unpack 0) (wrap I lo P chosenLine 0) := by
  have a : Judges Γ (unpack 0) (GlueLift.unpackType 0) :=
    closed (TT.checked 140 (by decide +kernel)) Γ
  have t : Judges Γ (wrap I lo P chosenLine 0) (.univ 1) :=
    closed (TT.checked 140 (by decide +kernel)) Γ
  exact a.conv t ((conversion _ _ 70).get (by decide +kernel)).down
variable {Γ : Env} {x : Expr}

theorem supplyTyped (h : Judges Γ x (compatibleEdges I lo P simpleCode 0)) :
    Judges Γ (supplyOp x) (supplied I lo P simpleCode 0) := by
  have a := ((RelativeGluing.specialize supplyChecked Γ).app (.basic .interval)).app (.basic .lo)
  exact ((a.app (pTyped Γ)).app (Categories.simplicialTyped Γ)).app h

theorem lineLiftTyped (h : Judges Γ x (compatibleEdges I lo P simpleCode 0)) :
    Judges Γ (lineLiftOp x) (liftRule 0) := by
  have a := ((RelativeGluing.specialize chooseReady Γ).app (.basic .interval)).app (.basic .lo)
  have b := ((a.app (pTyped Γ)).app (Categories.simplicialTyped Γ)).app (Categories.liftsTyped Γ)
  exact (b.app (wrapTyped Γ)).app (supplyTyped h)

theorem linePreserveTyped (h : Judges Γ x (compatibleEdges I lo P simpleCode 0)) :
    Judges Γ (linePreserveOp x) (preservesRule 0) := by
  have a := ((RelativeGluing.specialize preserveReady Γ).app (.basic .interval)).app (.basic .lo)
  have b := ((a.app (pTyped Γ)).app (Categories.simplicialTyped Γ)).app (LocalSelection.obligationTyped Γ)
  exact (b.app (GlueLift.identifyTyped Γ)).app (supplyTyped h)

end RSTT.FlatParameters.Derivation.MarkedRows
