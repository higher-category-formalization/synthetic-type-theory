import FlatParameters.ApplyRealization
import FlatParameters.SingleFamily
import FlatParameters.SubtypeCriterion

/-! Both the general proposition and the subtype of the original code
reduce to one closed derivation problem with four local parameters. -/
namespace RSTT.FlatParameters.Realization
open TT Derivation LocalSelection
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000
variable {Γ : Env} {x h u r v : Expr}

def allLines (u x h r v : Expr) := Expr.bind .lam x.power
  (forLine u (x.wk 0) (h.wk 0) (r.wk 0) (v.wk 0) (.var 0))

theorem allLinesTyped (hu : Judges (context .empty) u needed)
    {level : Nat} (hx : Judges Γ x (.univ level)) (hh : Judges Γ h (x.fn U))
    (hr : Judges Γ r (Categories.pointRezk x h))
    (hv : Judges Γ v (Triangle.inner x h)) :
    Judges Γ (allLines u x h r v) (compareLines x h) := by
  have e := Display.sectionWk hr x.power
  rw [Expr.closed_wk _ 0 (Categories.rezkTyped .empty).scope] at e
  have t := Judges.here (Γ:=Γ) (a:=x.power)
  rw [wk_power] at t
  have k := forLineTyped hu (hx.wk x.power) (hh.wkFn x.power) e (wkInner hv x.power) t
  unfold compareLines Display.sections Display.sectionBody Display.eval
  rw [wk_powMap,Expr.closed_wk _ 0 (obligationTyped .empty).scope]
  exact .lam hx.power k

theorem coherent (hu : Judges (context .empty) u needed)
    (hx : Judges Γ x (.univ 1)) (hh : Judges Γ h (x.fn U))
    (hr : Judges Γ r (Categories.pointRezk x h))
    (hv : Judges Γ v (Triangle.inner x h)) :
    Judges Γ (coherentProof x h (allLines u x h r v)) (Test.prop (Categories.coherent x h)) :=
  coherentProp hx hh (allLinesTyped hu hx hh hr hv)

open SubtypeTest
def forPairs (u : Expr) := allLines u pairs family (.one .fst (.one .snd evidence))
  (.one .fst (.one .snd (.one .snd evidence)))

theorem subtype (hu : Judges (context .empty) u needed) (Γ : Env) :
    Judges Γ (byPaths (forPairs u)) subobject :=
  sufficient (allLinesTyped hu (pairsTyped _) (familyTyped _) (rezkFibers _) (innerFamily _))

def comparisonProof (u : Expr) :=
  Test.flatProof last (coherentProof pairs family (forPairs u))

theorem comparison (hu : Judges (context .empty) u needed) (Γ : Env) :
    Judges Γ (comparisonProof u) SubtypeTest.comparison :=
  Test.flatProp (Categories.coherentTyped (pairsTyped _) (familyTyped _))
    (coherent hu (pairsTyped _) (familyTyped _) (rezkFibers _) (innerFamily _))

end RSTT.FlatParameters.Realization
