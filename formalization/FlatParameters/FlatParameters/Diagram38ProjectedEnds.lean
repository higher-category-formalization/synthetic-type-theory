import FlatParameters.Diagram38PairConst

/-! Commutation with both endpoint evaluations.  In particular, the top
and bottom are literally the constant families at the given endpoints. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Projection
open TT LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5800000
variable {Γ : Env} {a b c f g h p q : Expr} {i j k : Nat}

open Interval (X xTyped)

def extended := after TT.cat.power pairConst eval
def projectedPath := Expr.bind .lam TT.cat.power (.one .refl (Display.eval extended))

theorem extendedTyped (Γ : Env) : Judges Γ extended (TT.cat.power.fn (Fibers.ends X)) :=
  (powerTyped Γ).after (pairConstTyped Γ) (evalTyped Γ)

theorem endsOfProject (d : Expr) :
    Conv (twice (Fibers.p X) (Interval.project TT.cat) d) (.two .app extended d) := by
  have s (j : Bool) : Conv (after X (.two .app (Interval.project TT.cat) d) (Fibers.axis X j))
      (fixed (.two .app d (FlatParameters.Directed.endpoint j))) := by
    cases j
    · exact .trans (preBeta _ _ _ _ _).symm (Interval.projectSlice TT.cat d (.basic .lo))
    · exact .trans (preBeta _ _ _ _ _).symm (Interval.projectSlice TT.cat d (.basic .hi))
  refine .trans (Fibers.pBeta _ _) (.trans (.pack (.refl _) (s false) (s true)) (.symm ?_))
  exact .trans (afterBeta _ _ _ _)
    (.trans (.two (.refl _) (evalBeta d)) (pairConstBeta _ _))

theorem endsOfFrame (d : Expr) :
    Conv (twice (Fibers.q X) frame d) (.two .app extended d) :=
  .trans (.two (.refl _) (afterBeta _ _ _ _)) (.trans (Fibers.mapEnds _ _) (endsOfProject d))

theorem commutes (Γ : Env) : Judges Γ projectedPath
    (Specified.commutes TT.cat.power extended (Fibers.q X) frame) := by
  have e := ((extendedTyped Γ).wkFn TT.cat.power).applyFn .here
  have z := (xTyped Γ)
  have t := Judges.ident ((Fibers.endsTyped z).wk TT.cat.power)
    (((Fibers.qTyped z).wkFn TT.cat.power).applyFn (((frameTyped Γ).wkFn TT.cat.power).applyFn .here)) e
  have h : Conv (twice ((Fibers.q X).wk 0) (frame.wk 0) (.var 0)) (Display.eval extended) := by
    rw [Display.eval, Expr.closed_wk _ 0 (Fibers.qTyped (xTyped .empty)).scope,
      Expr.closed_wk _ 0 (frameTyped .empty).scope, Expr.closed_wk _ 0 (extendedTyped .empty).scope]
    exact endsOfFrame _
  exact .lam (powerTyped Γ) ((Judges.refl e).conv t (.two h.symm (.refl _)))

end RSTT.FlatParameters.Derivation.Diagram38.Projection
