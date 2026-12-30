import FlatParameters.Glue36Segments
import FlatParameters.Glue36Window

/-! Pass from the generic square to both marked arrows in the family over X × I. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Motion
open Transport35.Product
def law (top : Bool) (x a w : Form) := if top then shiftLaw x a w else climbLaw x a w
def test (n : Nat) (top : Bool) := Transport35.dataAt n all fun x a =>
  arr (Window.whole x a) (all (Window.selected x a) (law top x a))
def useMeet (t : Expr) :=
  evaluate (evaluate (evaluate (evaluate t (I 0) (lo 0)) (hi 0) (.basic .meet))
    (.basic .meetComm) (.basic .botLe)) (.basic .leTop) (.basic .intervalSet)
def atI (n : Nat) (top : Bool) :=
  let k := Derivation.shift 0 (Segments.op n top)
  Expr.two .app (if top then supply k else useMeet k) (P 0)
def term (n : Nat) (top : Bool) := evaluate (evaluate (atI n top) (X 5) (A 5))
  (Window.ready n) (W 5)
variable (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1)
include hn
theorem up : Judges Γ (atI n true) (test n true 0) := by
  have k := (Segments.ready n hn true).closed 0 Γ
  have p := (((k.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .join)
  have t := (((p.app (.basic .joinComm)).app (Relative.Lattice.joinBTyped Γ)).app
    (Relative.Lattice.joinHTyped Γ)).app (.basic .intervalSet)
  rcases hn with rfl|rfl <;> exact t.app (Promotion.DiagramTest.pTyped Γ)
theorem down : Judges Γ (atI n false) (test n false 0) := by
  have k := (Segments.ready n hn false).closed 0 Γ
  have p := (((k.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .meet)
  have t := (((p.app (.basic .meetComm)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .intervalSet)
  rcases hn with rfl|rfl <;> exact t.app (Promotion.DiagramTest.pTyped Γ)
theorem shiftTyped : Judges (stage Γ n) (term n true) (shiftLaw X A W 5) := by
  have k := ((up (stage Γ n) n hn).app (variableX Γ n)).app (variableA Γ n)
  exact (k.app (Window.readyTyped Γ n hn)).app (Window.selectedTyped Γ n hn)
theorem climbTyped : Judges (stage Γ n) (term n false) (climbLaw X A W 5) := by
  have k := ((down (stage Γ n) n hn).app (variableX Γ n)).app (variableA Γ n)
  exact (k.app (Window.readyTyped Γ n hn)).app (Window.selectedTyped Γ n hn)
end Motion

end RSTT.FlatParameters.Derivation.Glue36
