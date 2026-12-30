import FlatParameters.Glue36Transfer

/-! After substitution the only remaining inputs are the three facts about the two motions and the replacement of a marked edge. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Closing
open Transport35.Product
open Motion (mapStage atStage)
open GluingHorn.LocalCut (localUnary)
def initial (n : Nat) := Expr.two .app (Family.fromLocal n) (.var 1)
def enter (n : Nat) := evaluate (initial n) (X 7) (A 7)
def send := lam X (shift X A W)
def agreements := lam X (agreement X A W)
def raised := Motion.rising X A W
def step (n : Nat) := evaluate (enter n) (incoming X A W 7) (send 7)
def combine (n : Nat) := evaluate (step n) (agreements 7) (raised 7)
def needs := Family.target X A (incoming X A W) send agreements raised 7
def agreed := Family.agree I lo X A (incoming X A W) send
def after := all agreed fun c =>
  all (Initial.family I lo X A) (Family.target X A (incoming X A W) send c)
def test := move (sub atStage (Open.Components.targetTest 3))

variable (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1)
include hn
theorem stepTyped : Judges (stageWith Γ n) (step n) (after 7) := by
  have c : Judges (stageWith Γ n) (.var 1) (localUnary 0) :=
    (Judges.here (Γ:=(stage Γ n)) (a:=localUnary 0)).wk condition
  have s := (Family.fromLocalTyped (stageWith Γ n) n hn).applyFn c
  have x : Judges (stageWith Γ n) (X 7) (.univ n) := wk Γ n (variableX Γ n)
  have a : Judges (stageWith Γ n) (A 7) (arrow B 7) := wk Γ n (variableA Γ n)
  have v := (s.app x).app a
  have f : Judges (stageWith Γ n) (incoming X A W 7)
      (familyMap X (Transport35.level X A lo) (Transport35.level X A hi) 7) :=
    carry Γ n hn (Open.αReady .empty n)
  have g : Judges (stageWith Γ n) (send 7) (Family.send I hi X A 7) :=
    carry Γ n hn (Open.ShiftTest.sending .empty n)
  exact (v.app f).app g

theorem combineTyped : Judges (stageWith Γ n) (combine n) needs := by
  have c : Judges (stageWith Γ n) (agreements 7) (agreed 7) :=
    carry Γ n hn (Open.Components.agreementsTyped .empty n)
  have r : Judges (stageWith Γ n) (raised 7) (Initial.family I lo X A 7) :=
    wk Γ n (Motion.risingTyped Γ n hn)
  exact ((stepTyped Γ n hn).app c).app r
end Closing

end RSTT.FlatParameters.Derivation.Glue36
