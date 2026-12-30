import FlatParameters.Glue36ShiftAt

/-! Restrict to the point at height one. The marked section on the
constant family is stationary by the Rezk and Segal conditions. -/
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
def prescribed := shiftLaw x a w
def preservation := Expr.bind .lam (prescribed 4) (.two .app (.var 0) ((fixed 4).wk 0))
def test := (topTest 4).fn ((complete 4).fn (final 4))
def finish := Expr.two .app Stationary.result (upper 4)

variable (Γ : Env) (n : Nat)
theorem preservationTyped :
    Judges (point Γ n) preservation ((prescribed 4).fn (allShifts 4)) := by
  have z := (ShiftTest.typed Γ n).wk (x 3)
  have u₀ : Judges (point Γ n) (fixed 4) (arr I x 4) :=
    .lam (.basic .interval) ((uReady Γ n).wk _)
  have w : Judges ((point Γ n).bind (prescribed 4)) (.var 0) ((prescribed 4).wk 0) := .here
  have h : Judges ((point Γ n).bind (prescribed 4)) (.two .app (.var 0) ((fixed 4).wk 0))
      ((raw 4).wk 0) := w.app (u₀.wk _)
  exact .lam z (h.conv ((shiftsSort Γ n).wk _) (convWk rawBeta))

theorem segSort : Judges (point Γ n) (topTest 4) (.univ 0) :=
  Triangle.segalTyped (topReady Γ n)
theorem rezSort : Judges (point Γ n) (complete 4) (.univ 0) :=
  (Stationary.completeTyped (point Γ n)).inst (topReady Γ n)
theorem finishTyped : Judges (point Γ n) finish test := by
  let body := all (arr I upper) (fun t => arr (TT.localEdge constantTarget t)
    (all I fun i => all I fun j => eq (app t i) (app t j))) 4
  have k : Judges (point Γ n) finish ((topTest 4).fn ((complete 4).fn body)) :=
    (Stationary.constantTyped _).app (topReady Γ n)
  have p : Conv (TT.localEdge constantTarget (free 4) 5)
      (two P constantTarget (free 4) 5) :=
    .symm (.trans (.two .beta (.refl _)) .beta)
  have e : Conv
      (all (arr I upper) (fun t => arr (TT.localEdge constantTarget t)
        (all I fun i => all I fun j => eq (app t i) (app t j))) 4) (final 4) :=
    .bind (.refl _) (.bind p (.refl _))
  have w : Conv ((complete 4).fn body) ((complete 4).fn (final 4)) :=
    .bind (.refl _) (convWk e)
  exact k.conv ((segSort Γ n).fn ((rezSort Γ n).fn (finalSort Γ n)))
    (.bind (.refl _) (convWk w))

end Through
end Open
end RSTT.FlatParameters.Derivation.Glue36
