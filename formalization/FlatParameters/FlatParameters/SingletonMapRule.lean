import FlatParameters.SingletonMapContract
import FlatParameters.GlueLiftApplication

/-! Instantiate the preservation test with local edges, pointwise Segal and Rezk conditions, and coherent target lifts. -/
namespace RSTT.FlatParameters.Derivation.SingletonMap
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

def specialized := evaluate
  (evaluate (evaluate (evaluate Lines.op (I 0) (lo 0)) (P 0) Realization.segalCode)
    Categories.rezk Categories.lifts) Stationary.result (GlueLift.unpack 0)
def rule := Lines.claim I lo P VerticalTransport.segalCode RelativeGluing.rezkCode GlueLift.chosenLine

theorem specializedTyped (Γ : Env) : Judges Γ specialized (rule 0) := by
  have a := ((Lines.typed Γ).app (.basic .interval)).app (.basic .lo)
  have b := (a.app (Promotion.DiagramTest.pTyped Γ)).app (Realization.codeTyped Γ)
  have c := (b.app (Categories.rezkTyped Γ)).app (Categories.liftsTyped Γ)
  exact (c.app (VerticalTransport.stableTyped Γ)).app (GlueLift.decodeTyped Γ)

def premise (x a d z : Expr) :=
  (Base.lines x).fn ((Display.sections x Realization.segalCode a).fn
    ((Categories.pointRezk x a).fn ((Display.sections x Realization.segalCode d).fn
      ((Categories.pointRezk x d).fn ((Categories.coherent x d).fn z)))))
def body := premise (.var 3) (.var 2) (.var 1) GlueLift.preservesBody

theorem sub_premise (s : Sub) (x a d z : Expr) :
    sub s (premise x a d z) = premise (sub s x) (sub s a) (sub s d) (sub s z) := by
  simp only [premise,sub_fn,Base.sub_lines,Categories.pointRezk,Categories.coherent,
    Transpose.tested,Display.sub_sections,Transpose.sub_cubes,Transpose.sub_act,
    constSub s (Realization.codeTyped .empty),
    constSub s (Categories.rezkTyped .empty), constSub s (Categories.liftsTyped .empty)]

variable {Γ : Env} {x a b h : Expr}
theorem opened (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hb : Judges Γ b (x.fn (.univ 0))) (hh : Judges Γ h (RelativeGluing.Map x a b)) :
    Judges Γ (evaluate (evaluate specialized x a) b h)
      (premise x a b (GlueLift.Preserves x a b h)) := by
  have u : Judges Γ specialized (GlueLift.arrows 1 body) := specializedTyped Γ
  have j := GlueLift.applyGraph u hx ha hb hh
  rw [body,sub_premise,sub,sub,sub,GlueLift.atBase,GlueLift.atSource,GlueLift.atTarget] at j
  exact j

end RSTT.FlatParameters.Derivation.SingletonMap
