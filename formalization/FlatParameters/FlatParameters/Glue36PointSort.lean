import FlatParameters.Glue36ShiftSort

/-! The three types needed at a point of the base, with the
endpoint-adjusted maps kept as parameters. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap rows arrow slice)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 6500000
set_option pp.maxSteps 650

namespace Open
namespace Through

namespace Variables
open MarkedRows.Variables (valid checkOpen)
def i := free 0
def b := free 1
def e := free 2
def m := free 3
def a := free 4
def f := free 5
def g := free 6
def k := free 7

def entries :=
  [shiftType i e a 6, arr (app a b) (app a e) 5, arrow i 4, GlueLift.mapType i 3, i 2, i 1, U 0 0]
def scope := entries.foldr (fun t d => Scope.bind d t) Scope.empty
def last := scope.bind (all i (fun j => arr (app a b) (app a j)) 7)
theorem station : Every scope.env (Passage.target i e m a 7) (.univ 0) :=
  checkOpen (σ:=scope) (by unfold valid; decide +kernel)
theorem changes : Every scope.env (all (arr i i) (Passage.marked i e m a g) 7) (.univ 0) :=
  checkOpen (σ:=scope) (by unfold valid; decide +kernel)
theorem result : Every last.env (Passage.compare i b a f g k 8) (.univ 0) :=
  checkOpen (σ:=last) (by unfold valid; decide +kernel)
end Variables

open Transpose (add)
def baseData := add (add (add (add basics (P 0)) (curve 4)) (introLine 4)) (step 4)
def climbData := add baseData (climb x a w u 4)
variable (Γ : Env) (n : Nat)

theorem assigned : SubOK Variables.scope.env (point Γ n) baseData := by
  let Δ := point Γ n
  unfold Variables.scope Variables.entries baseData basics
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact shiftReady Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact mapReady Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact curveReady Γ n)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Promotion.DiagramTest.pTyped Δ)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .hi)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .lo)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .interval)
  intro i t ρ h
  cases h.1

theorem finalSort : Judges (point Γ n) (final 4) (.univ 0) :=
  MarkedRows.fromOpen (σ:=Variables.scope) (assigned Γ n) Variables.station
theorem shiftsSort : Judges (point Γ n) (allShifts 4) (.univ 0) :=
  MarkedRows.fromOpen (σ:=Variables.scope) (assigned Γ n) Variables.changes
theorem intendedSort : Judges (point Γ n) (intended 4) (.univ 0) := by
  have d : SubOK Variables.last.env (point Γ n) climbData :=
    @Transpose.extend _ _ _ _ .plain _ (assigned Γ n) (by exact climbTyped Γ n)
  exact MarkedRows.fromOpen (σ:=Variables.last) d Variables.result

end Through
end Open
end RSTT.FlatParameters.Derivation.Glue36
