import FlatParameters.Glue36UpperFiber

/-! Apply composition through an intermediate point to the line chosen by
meet and the shift defined by join. -/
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

def status := evaluate (put finish) sg rz
def crossing := Expr.two .app (put preservation) (.var 1)
def output := evaluate (put applied) status crossing
def valuesAt := (localAt 7).fn ((atShifts 7).fn (conclusion 7))
def entry := (prescribed 7).fn (atShifts 7)
def atFiber := (TT.segal E 7).fn ((TT.rezk E 7).fn (localAt 7))

variable (Γ : Env) (n : Nat)

theorem routeTyped : Judges (index Γ n) (put applied) valuesAt := by
  have e : put residual = valuesAt := by decide +kernel
  exact e ▸ samePoint Γ n (appliedTyped Γ n)

theorem localTyped : Judges (index Γ n) status (localAt 7) := by
  have h : Judges (index Γ n) (put finish) atFiber := by
    have e : put test = atFiber := by decide +kernel
    exact e ▸ samePoint Γ n (finishTyped Γ n)
  exact (h.applyFn (segal Γ n)).applyFn (completeAt Γ n)

theorem crossingTyped : Judges (index Γ n) crossing (atShifts 7) := by
  have h : Judges (index Γ n) (put preservation) entry := by
    have e : put ((prescribed 4).fn (allShifts 4)) = entry := by decide +kernel
    exact e ▸ samePoint Γ n (preservationTyped Γ n)
  have v : Judges (index Γ n) (.var 1) (prescribed 7) :=
    (Judges.here (Γ:=((context Γ n).bind rez).bind (inner.wk 0))
      (a:=(marks.wk 0).wk 0)).wk _
  exact h.applyFn v

theorem outputTyped : Judges (index Γ n) output (conclusion 7) :=
  ((routeTyped Γ n).applyFn (localTyped Γ n)).applyFn (crossingTyped Γ n)

end Through

open Through (rez inner marks)
def through := Expr.bind .lam rez (.bind .lam (inner.wk 0)
  (.bind .lam ((marks.wk 0).wk 0) (.bind .lam (x 6) Through.output)))
def throughType := rez.fn (inner.fn (marks.fn (throughLaw x a w 3)))

theorem throughTyped (Γ : Env) (n : Nat) : Judges (context Γ n) through throughType := by
  have t := ((ShiftTest.typed Γ n).wk rez).wk (inner.wk 0)
  have k := (((xReady Γ n).wk rez).wk (inner.wk 0)).wk ((marks.wk 0).wk 0)
  have r : Judges (Through.extra Γ n) (.bind .lam (x 6) Through.output)
      ((((throughLaw x a w 3).wk 0).wk 0).wk 0) := by
    have e : Expr.bind .pi (x 6) (Through.conclusion 7) =
        (((throughLaw x a w 3).wk 0).wk 0).wk 0 := by decide +kernel
    exact e ▸ Judges.lam k (Through.outputTyped Γ n)
  exact .lam (Through.familyRezkSort Γ n)
    (.lam ((Through.innerSort Γ n).wk rez) (.lam t r))

end Open
end RSTT.FlatParameters.Derivation.Glue36
