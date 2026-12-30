import FlatParameters.SquareTransportDerived
import FlatParameters.Glue36ClassifiedAssignment

/-! Specialize to the actual classifier tests in the open square context. -/
namespace RSTT.FlatParameters.Derivation.SquareTransport
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open TT.Form TT.Induction Disjunction
open RelativeGluing (arrow rows product slice specialize)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P pTyped)
open GlueLift (marks select unique mapType)
open Transport35.Square (horizontal diag sweep triangles grid picked)
open Transport35.Faces (condition)

open Promotion.Squares (X A W R V Q stage context baseAt atFamily atComplete atInner atChoices atPlane)
open GlueLift (atLines chosenLine compares)
namespace Open

def given := condition I TT.simplex TT.edge01 TT.edge12 TT.diagonal P X A
def supplied := atLines I X chosenLine A
def determined := atLines I X compares A
def raw := lam (arr I X) fun u => two GlueLift.unpack (mapTo I A u) (app W u)
def result := Choice.equation I lo hi A W Q
def derived := Choice.equation I lo hi A raw Q
def start := evaluate
  (evaluate (evaluate (evaluate Derived.op (I 0) (lo 0)) (hi 0) (.basic .meet))
    (.basic .botLe) (.basic .leTop)) (.basic .leSelf) (P 0)
def configured := evaluate (evaluate start Categories.lifts LocalSelection.obligation)
  (GlueLift.unpack 0) (LocalSelection.raw Selection.sufficient)
def assigned := evaluate configured (X 6) (A 6)
def proof := evaluate assigned (W 6)
  (Realization.allLines Realization.inverseData (X 6) (A 6) (R 6) (V 6))
def criterion := Expr.two .app (evaluate (evaluate (EdgeComposition.composition 1)
  (X 6) (A 6)) (R 6) (V 6)) (W 6)
def term := evaluate proof criterion (Q 6)
variable (Γ : Env)
theorem criterionTyped : Judges (context Γ 1) criterion (given 6) := by
  have t := EdgeComposition.compositionTyped1 (context Γ 1)
  have u := (t.app (baseAt Γ 1)).app (atFamily Γ 1)
  exact ((u.app (atComplete Γ 1)).app (atInner Γ 1)).app (atChoices Γ 1)

theorem proofTyped : Judges (context Γ 1) term (derived 6) := by
  have t := specialize Derived.ready (context Γ 1)
  have u := ((t.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)
  have k := ((u.app (.basic .meet)).app (.basic .botLe)).app (.basic .leTop)
  have p := (k.app (.basic .leSelf)).app (pTyped _)
  have g := (p.app (Categories.liftsTyped _)).app (LocalSelection.obligationTyped _)
  have l := (g.app (GlueLift.decodeTyped _)).app (GlueLift.identifyTyped _)
  have v := (l.app (baseAt Γ 1)).app (atFamily Γ 1)
  have h : Judges (context Γ 1) (W 6) (supplied 6) := atChoices Γ 1
  have m := Realization.allLinesTyped (Realization.inverseDataTyped .empty) (baseAt Γ 1)
    (atFamily Γ 1) (atComplete Γ 1) (atInner Γ 1)
  have d : Judges (context Γ 1) _ (determined 6) := m
  have b := (v.app h).app d
  exact (b.app (criterionTyped Γ)).app (atPlane Γ 1)
end Open
end RSTT.FlatParameters.Derivation.SquareTransport
