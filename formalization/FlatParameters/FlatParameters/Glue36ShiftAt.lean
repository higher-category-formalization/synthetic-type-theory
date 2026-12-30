import FlatParameters.Glue36PointSort

/-! The rule on a fiber and the constant first-coordinate instance
of the global preservation hypothesis. -/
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
def fixed := const I u
def onRow := row x a fixed (free 4)
def onFloor := floor x a fixed hi
def onRise := pushUp I ShiftTest.send fixed (free 4) (free 5)
def raw := all (arr I I) fun k =>
  all (rows I (row x a fixed k)) fun t => arr (two P (row x a fixed k) t)
    (two P onFloor (pushUp I ShiftTest.send fixed k t))

theorem rowBeta : Conv (onRow 5) (atLine 5) :=
  .bind (.refl _) (.trans (.two (.refl _) (.pack (.refl _) .beta (.refl _))) (.symm .beta))
theorem floorBeta : Conv (onFloor 4) (const I upper 4) :=
  .bind (.refl _) (.trans (.two (.refl _) (.pack (.refl _) .beta (.refl _))) (.symm .beta))
theorem riseBeta : Conv (onRise 6) (Passage.push I step (free 4) (free 5) 6) :=
  .bind (.refl _) (.two (.two (.trans (.two (.refl _) .beta) .beta) (.refl _)) (.refl _))
theorem rawBeta : Conv (raw 4) (allShifts 4) := by
  have d : Conv (rows I onRow 5) (rows I atLine 5) :=
    .bind (.refl _) (.two (convWk rowBeta) (.refl _))
  have v : Conv (two P onRow (free 5) 6) (two P atLine (free 5) 6) :=
    .two (.two (.refl _) (convWk rowBeta)) (.refl _)
  have s : Conv (two P onFloor onRise 6)
      (two P (const I upper) (Passage.push I step (free 4) (free 5)) 6) :=
    .two (.two (.refl _) (convWk (convWk floorBeta))) riseBeta
  exact .bind (.refl _) (.bind d (.bind v (convWk s)))

def enter :=
  let i := evaluate (evaluate (Derivation.shift 0 Passage.result) (I 0) (lo 0)) (hi 0) (.basic .meet)
  evaluate (evaluate i (.basic .meetComm) (.basic .botLe)) (.basic .leTop) (P 0)
def applied :=
  Expr.two .app (evaluate (evaluate enter (curve 4) (introLine 4)) (step 4) (pick 4)) (accord 4)
def residual := (final 4).fn ((allShifts 4).fn (intended 4))

variable (Γ : Env) (n : Nat)
theorem appliedTyped : Judges (point Γ n) applied residual := by
  let Δ := point Γ n
  have h := Passage.resultReady.closed 0 Δ
  have a := (((h.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app (.basic .meet)
  have b := (((a.app (.basic .meetComm)).app (.basic .botLe)).app (.basic .leTop)).app
    (Promotion.DiagramTest.pTyped Δ)
  have c := ((b.app (curveReady Γ n)).app (mapReady Γ n)).app (shiftReady Γ n)
  have d : Judges Δ applied ((final 4).fn ((allShifts 4).fn (after 4))) :=
    (c.app (pickTyped Γ n)).app (accordReady Γ n)
  exact d.conv ((finalSort Γ n).fn ((shiftsSort Γ n).fn (intendedSort Γ n)))
    (.bind (.refl _) (convWk (.bind (.refl _) (convWk startBeta))))

end Through
end Open
end RSTT.FlatParameters.Derivation.Glue36
