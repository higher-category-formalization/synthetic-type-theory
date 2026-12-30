import FlatParameters.Glue36Insert

/-! A family over X × I and choices on every line, at an arbitrary base universe. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Open
open Transport35 (vertical level allLines)
open GluingHorn (mapTo)
def x := free 0
def a := free 1
def w := free 2
def u := free 3
def base := product x I
def α := incoming x a w
def curve := vertical x a u
def maps := forward x a w u
def step := shift x a w u
def introLine := app α u
def upper := app curve hi
def lower := app curve lo

def first (Γ : Env) (n : Nat) := Γ.bind (U n 0)
def second (Γ : Env) (n : Nat) := (first Γ n).bind (arr base (U 0) 1)
def context (Γ : Env) (n : Nat) := (second Γ n).bind (allLines x a 2)
def point (Γ : Env) (n : Nat) := (context Γ n).bind (x 3)

variable (Γ : Env) (n : Nat)

theorem baseReady : Judges (first Γ n) (base 1) (.univ n) := by
  have y := Products.pairTyped (Judges.here (Γ:=Γ) (a:=U n 0)) (.basic .interval)
  rw [Nat.max_zero] at y
  exact y
theorem familyReady : Judges (first Γ n) (arr base (U 0) 1) (.univ (max n 1)) :=
  (baseReady Γ n).fn (.typeU 0)
theorem linesReady : Judges (second Γ n) (allLines x a 2) (.univ n) := by
  let z := arr I base 2
  let Δ := (second Γ n).bind z
  have v : Judges Δ (.var 0) (arr I base 3) := .here
  have d : Judges Δ (a 3) (arr base (U 0) 3) :=
    (Judges.here (Γ:=first Γ n) (a:=arr base (U 0) 1)).wk z
  have k : Judges Δ (mapTo I a (free 2) 3) LocalSelection.edge :=
    .lam (.basic .interval) ((d.wk (I 3)).app ((v.wk (I 3)).app .here))
  have l : Judges (Δ.bind LocalSelection.edge) (TT.hasLocal (free 0) 1) (.univ 0) :=
    ofOld (g:=[LocalSelection.edge]) (TT.checked 95 (by decide +kernel)) (Extends.empty.bind _)
  have t : Judges (second Γ n) z (.univ n) := Judges.fn (.basic .interval) ((baseReady Γ n).wk _)
  have h := Judges.pi t (l.inst k)
  rw [Nat.max_zero] at h
  exact h
theorem xReady : Judges (context Γ n) (x 3) (.univ n) :=
  ((Judges.here (Γ:=Γ) (a:=U n 0)).wk (arr base (U 0) 1)).wk (allLines x a 2)
theorem aReady : Judges (context Γ n) (a 3) (arr base (U 0) 3) :=
  (Judges.here (Γ:=first Γ n) (a:=arr base (U 0) 1)).wk (allLines x a 2)
theorem wReady : Judges (context Γ n) (w 3) (allLines x a 3) := .here
theorem baseSorted : Judges (context Γ n) (base 3) (.univ n) := by
  have y := Products.pairTyped (xReady Γ n) (.basic .interval)
  rw [Nat.max_zero] at y
  exact y
theorem uReady : Judges (point Γ n) (u 4) (x 4) := .here

theorem curveReady : Judges (point Γ n) (curve 4) LocalSelection.edge := by
  have d := ((aReady Γ n).wk (x 3)).wk (I 4)
  have p := ((baseSorted Γ n).wk (x 3)).wk (I 4)
  exact .lam (.basic .interval) (d.app (.pack p ((uReady Γ n).wk (I 4)) .here))

end Open

end RSTT.FlatParameters.Derivation.Glue36
