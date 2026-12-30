import FlatParameters.Glue36Rows
import FlatParameters.Glue36Through
import FlatParameters.Glue36Choose
import FlatParameters.Glue36Pairwise

/-! Check the endpoint and composite comparisons after introducing the first-coordinate lambda. These are ordinary beta conversions. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Open.Components
def rising := Motion.rising x a w
def sending := ShiftTest.send
def agreements := lam x (agreement x a w)
def agreementType := Family.agree I lo x a α sending
def throughTest := Family.through I lo x a α sending rising
def targetTest := Family.test I lo hi P x a α sending agreements

theorem agreesBeta : Conv (compatible lo curve introLine step 4)
    (compatible lo curve introLine (app sending u) 4) :=
  .bind (.refl _) (.two (.refl _) (.two (.two (.symm .beta) (.refl _)) (.refl _)))
theorem throughBeta : Conv (throughLaw x a w 3) (throughTest 3) :=
  .bind (.refl _) (.bind (.refl _) (.bind (.refl _) (.two (.refl _)
    (.two (.two (.symm .beta) (.refl _)) (.two (.two (.symm .beta) (.refl _)) (.refl _))))))

variable (Γ : Env) (n : Nat)
theorem agreementsTyped : Judges (context Γ n) (agreements 3) (agreementType 3) := by
  have z := (curveReady Γ n).app (.basic .lo)
  have d := ((curveReady Γ n).app (.basic .hi)).wk (lower 4)
  have p := (mapReady Γ n).wk (lower 4)
  have g := ((ShiftTest.sending Γ n).wk (x 3)).app (uReady Γ n)
  have q := (g.app (.basic .lo)).wk (lower 4)
  have h := Judges.pi z (Judges.ident d (p.app .here) (q.app .here))
  exact .lam (xReady Γ n) ((accordReady Γ n).conv h agreesBeta)

theorem throughSort : Judges (context Γ n) (throughTest 3) (.univ n) := by
  have z := ((curveReady Γ n).app (.basic .lo)).wk (I 4)
  have d := (((curveReady Γ n).app (.basic .hi)).wk (I 4)).wk (lower 5)
  have p := ((mapReady Γ n).wk (I 4)).wk (lower 5)
  have g := ((ShiftTest.sending Γ n).wk (x 3)).app (uReady Γ n)
  have r := ((Motion.Source.typed Γ n).wk (x 3)).app (uReady Γ n)
  have q := ((g.wk (I 4)).app .here).wk (lower 5)
  have m := ((r.wk (I 4)).app .here).wk (lower 5)
  have t := Judges.pi (xReady Γ n) (Judges.pi (Judges.basic .interval)
    (Judges.pi z (Judges.ident d (p.app .here) (q.app (m.app .here)))))
  simp only [Nat.max_zero] at t
  exact t

def position := app ShiftTest.v (free 8)
def baseAt := Transport35.vertical x a position
def incomingAt := app α position
def atPair := insert I lo hi baseAt incomingAt
  (app sending position) (app agreements position)
theorem insertBeta : Conv (atPair 9) (atPoint x a w position 9) := by
  let p := position
  let base := baseAt
  let f := incomingAt
  let template := insert I lo hi (free 0) (free 1) (free 2) (free 3) 4
  let args := fun g h => Transpose.add (Transpose.add (Transpose.add
    (Transpose.add (fun _ => .univ 0) (base 9)) (f 9)) g) h
  refine convSub (s:=args (app sending p 9) (app agreements p 9))
    (t:=args (shift x a w p 9) (agreement x a w p 9)) ?_ template
  intro k
  match k with
  | 0 => exact .beta
  | 1 => exact .beta
  | _+2 => exact .refl _

theorem pairBeta : Conv (targetTest 3) (pairwise x a w 3) :=
  .bind (.refl _) (.bind (.refl _) (.bind (.refl _) (.bind (.refl _)
    (.two (.refl _) (.bind (.refl _) (.two
      (.two (.bind (.refl _) (.two insertBeta (.refl _))) (.refl _)) (.refl _)))))))

end Open.Components

end RSTT.FlatParameters.Derivation.Glue36
