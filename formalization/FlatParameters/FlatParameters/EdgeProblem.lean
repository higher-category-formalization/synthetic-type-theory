import FlatParameters.EdgeSquares

/-! The total-space cut returns a section in eta-expanded form. It has the same restriction to each face. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

namespace Goal
open Promotion.Squares (X A stage pointTyped familyTyped)
open Promotion.DiagramTest (P)
open Inner (T)
set_option pp.maxSteps 800
set_option maxHeartbeats 400000
def face := arr T X 5
def f := free 5
def d := lam T fun z => app A (app f z)
def fiber := rows T d 6
def t := free 6
def eta := lam T (app t)
def under (Γ : Env) (n : Nat) := ((stage Γ n).bind face).bind fiber
def replace : Sub := Transpose.add (Transpose.add (fun _ => .univ 0) (d 7)) (.var 0)
def raw := Total.overTriangles T Total.marks X A 5
def target := problem X A 5
variable (Γ : Env) (n : Nat)
theorem baseTyped : Judges (stage Γ n) (X 5) (.univ n) :=
  (((Promotion.Squares.pointTyped Γ n).wk _).wk _).wk _
theorem familyTypedAt : Judges (stage Γ n) (A 5) ((X 5).fn (.univ 0)) :=
  (((familyTyped Γ n).wkFn _).wkFn _).wkFn _
theorem alongTyped : Judges ((stage Γ n).bind face) (d 6) (arrow T 6) := by
  have r := ((familyTypedAt Γ n).wkFn face).wkFn Triangle.shape
  have q : Judges ((stage Γ n).bind face) (.var 0) (Triangle.shape.fn (X 6)) :=
    Judges.here (a:=face)
  exact .lam (Triangle.shapeTyped _) (r.applyFn ((q.wkFn _).applyFn .here))
theorem fiberTyped : Judges ((stage Γ n).bind face) fiber (.univ 0) :=
  .pi (Triangle.shapeTyped _) (Display.evalTyped (alongTyped Γ n))
theorem assigned : SubOK (Inner.context .empty) (under Γ n) replace := by
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Judges.here (a:=fiber))
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact (alongTyped Γ n).wk fiber)
  intro k a ρ z
  cases z.1
theorem typed : Judges (stage Γ n) target (.univ (max (max 0 n) 0)) := by
  have h : Judges (under Γ n) (Total.given d t 7) (.univ 0) :=
    ((Total.lowerTyped .empty).fn (targetSort .empty)).replace (assigned Γ n)
  exact .pi ((Triangle.shapeTyped _).fn (baseTyped Γ n)) (.pi (fiberTyped Γ n) h)
theorem alongBeta (e : Form) : Conv (onEdge I e P d eta 7) (onEdge I e P d t 7) :=
  .two (.refl _) (.bind (.refl _) .beta)
theorem arrCongr {a b c d : Expr} (h : Conv a b) (k : Conv c d) : Conv (a.fn c) (b.fn d) :=
  .bind h (convWk k)
theorem givenBeta : Conv (Total.given d eta 7) (Total.given d t 7) :=
  arrCongr (alongBeta TT.edge01)
    (Products.pairCongr (arrCongr (alongBeta TT.edge12) (alongBeta TT.diagonal))
      (arrCongr (alongBeta TT.diagonal) (alongBeta TT.edge12)))
theorem beta : Conv raw target :=
  .bind (.refl _) (.bind (.refl _) (.trans (.trans (.two .beta (.refl _)) .beta) givenBeta))
end Goal

end RSTT.FlatParameters.Derivation.EdgeComposition
