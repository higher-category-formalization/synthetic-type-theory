import FlatParameters.Glue36Offer

/-! The preservation hypothesis for the endpoint-adjusted shift,
at an arbitrary universe for the base. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap rows arrow slice)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 6500000
set_option pp.maxSteps 650

namespace Open
namespace ShiftTest

def path := arr I x 3
def height := arr I I 4
def v := free 3
def k := free 4
def t := free 5
def r := free 6
def input := row x a v k
def output := floor x a v hi
def source := rows I input 5
def send := lam x (shift x a w)
def sent := pushUp I send v k t
def lines (Γ : Env) (n : Nat) := ((context Γ n).bind path).bind height
def tests (Γ : Env) (n : Nat) := (lines Γ n).bind source
def index (Γ : Env) (n : Nat) := (tests Γ n).bind (I 6)

variable (Γ : Env) (n : Nat)
theorem onPath : Judges (lines Γ n) (v 5) (arr I x 5) :=
  (Judges.here (Γ:=context Γ n) (a:=path)).wk _
theorem atHeight : Judges (lines Γ n) (k 5) (arr I I 5) := .here
theorem sort : Judges (lines Γ n) (base 5) (.univ n) :=
  ((baseSorted Γ n).wk _).wk _
theorem types : Judges (lines Γ n) (a 5) (arr base (U 0) 5) :=
  ((aReady Γ n).wk _).wk _
theorem atInput : Judges (lines Γ n) (input 5) LocalSelection.edge := by
  have p := ((onPath Γ n).wk (I 5)).app .here
  have q := ((atHeight Γ n).wk (I 5)).app .here
  exact .lam (.basic .interval)
    (((types Γ n).wk (I 5)).app (.pack ((sort Γ n).wk (I 5)) p q))
theorem atOutput : Judges (lines Γ n) (output 5) LocalSelection.edge := by
  have p := ((onPath Γ n).wk (I 5)).app .here
  exact .lam (.basic .interval)
    (((types Γ n).wk (I 5)).app (.pack ((sort Γ n).wk (I 5)) p (.basic .hi)))
theorem sourceSort : Judges (lines Γ n) source (.univ 0) :=
  .pi (.basic .interval) (((atInput Γ n).wk (I 5)).app .here)

theorem sending : Judges (context Γ n) (send 3)
    (all x (fun y => shiftType I hi (Transport35.vertical x a y)) 3) :=
  .lam (xReady Γ n) (shiftReady Γ n)
theorem sentTyped : Judges (tests Γ n) (sent 6) (rows I output 6) := by
  have p := (((onPath Γ n).wk source).wk (I 6)).app .here
  have q := (((atHeight Γ n).wk source).wk (I 6)).app .here
  have f := ((((sending Γ n).wk path).wk height).wk source).wk (I 6)
  have b := (sort Γ n).wk source
  have a₀ := ((types Γ n).wk source).wk (I 6)
  have args := (((onPath Γ n).wk source).wk (I 6)).app .here
  have curve := Judges.lam (Judges.basic .interval)
    ((a₀.wk (I 7)).app (.pack ((b.wk (I 6)).wk (I 7)) (args.wk (I 7)) .here))
  have h : Judges (tests Γ n) (t 6) (rows I input 6) := .here
  have y := (h.wk (I 6)).app .here
  have r := y.conv (curve.app q) (.trans .beta (.symm .beta))
  have u := ((f.app p).app q).app r
  have e := (((atOutput Γ n).wk source).wk (I 6)).app .here
  exact .lam (.basic .interval) (u.conv e (.trans .beta (.symm .beta)))

theorem typed : Judges (context Γ n) (shiftLaw x a w 3) (.univ n) := by
  have z := Promotion.DiagramTest.pTyped (tests Γ n)
  have left := (z.app ((atInput Γ n).wk source)).app .here
  have right := (z.app ((atOutput Γ n).wk source)).app (sentTyped Γ n)
  have r := Judges.pi (Judges.fn (Judges.basic .interval) (xReady Γ n))
    (Judges.pi (Judges.fn (.basic .interval) (.basic .interval))
      (Judges.pi (sourceSort Γ n) (left.fn right)))
  simp only [Nat.max_zero] at r
  exact r

end ShiftTest
end Open
end RSTT.FlatParameters.Derivation.Glue36
