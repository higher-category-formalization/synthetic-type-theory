import FlatParameters.Glue36PairwiseSort

/-! Both forms of the preservation condition are well-formed in the indicated universe. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open Promotion.DiagramTest (P pTyped)
namespace Open.ShiftTest
variable (Γ : Env) (n : Nat)
theorem imageTyped : Judges (tests Γ n) (onSection 6) (RelativeGluing.rows I goal 6) := by
  have h : Judges (tests Γ n) (t 6) (RelativeGluing.rows I input 6) := .here
  have e := ((h.wk (I 6)).app .here)
  have q := Judges.lam (Judges.basic .interval) (sendTyped Γ n)
  have d := ((q.wk (I 6)).app .here).app e
  exact .lam (.basic .interval) d
theorem pairsSort : Judges (context Γ n) (pairwise x a w 3) (.univ n) := by
  have z := pTyped (tests Γ n)
  have left := (z.app ((atInput Γ n).wk source)).app .here
  have right := (z.app ((goalTyped Γ n).wk source)).app (imageTyped Γ n)
  have r := Judges.pi (Judges.fn (Judges.basic .interval) (xReady Γ n))
    (Judges.pi (Judges.fn (.basic .interval) (.basic .interval))
      (Judges.pi (sourceSort Γ n) (left.fn right)))
  simp only [Nat.max_zero] at r
  exact r
end Open.ShiftTest

namespace Lines
open MarkedRows.Variables (checkOpen valid)
def i := free 0
def m := free 1
def s := free 2
def a := free 3
def b := free 4
def f := free 5
def frame (n : Nat) :=
  ([familyMap s a b 5,arr s (U 0) 4,arr s (U 0) 3,U n 2,GlueLift.mapType i 1,U 0 0] :
    List Expr).foldr (fun y u => Scope.bind u y) Scope.empty
theorem sorted (n : Nat) (hn : n = 0 ∨ n = 1) :
    Every (frame n).env (GlueLift.markMap i m s a b f 6) (.univ n) := by
  rcases hn with rfl|rfl <;> exact checkOpen (by unfold valid; decide +kernel)
end Lines

namespace Open
open Transpose (add)
def full := GlueLift.markMap I P base a target (glue x a w)
def assignment :=
  add (add (add (add (add (add (fun _ => .univ 0) (I 0)) (P 0)) (base 3)) (a 3)) (target 3))
    (glue x a w 3)
theorem fullSort (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges (context Γ n) (full 3) (.univ n) := by
  have t : SubOK (Lines.frame n).env (context Γ n) assignment := by
    unfold Lines.frame assignment
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact mapTyped Γ n)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact targetReady Γ n)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact aReady Γ n)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact baseSorted Γ n)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact pTyped _)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .interval)
    intro i t ρ h
    cases h.1
  exact MarkedRows.fromOpen (σ:=Lines.frame n) t (Lines.sorted n hn)
end Open

end RSTT.FlatParameters.Derivation.Glue36
