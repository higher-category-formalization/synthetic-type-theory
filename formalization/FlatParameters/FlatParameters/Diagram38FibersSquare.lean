import FlatParameters.Diagram38FibersEnds
import FlatParameters.Diagram38FibersFlat

/-! Each restricted name reduces to the original classifier map at that end. -/
namespace RSTT.FlatParameters.Derivation.Diagram38.Fibers
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open RelativeGluing (Product sub_Product productTyped)
open Glue36.Applied (args)
variable {Γ : Env} {x d r u v : Expr}

theorem readAxis (x d : Expr) (j : Bool) :
    Conv (.one .fst (axisName (args x (decoded x d) (witness x d)) (name x d) j))
      (after x d (axis x j)) := by
  apply Conv.trans .fst
  apply afterCongr
  · exact .fst
  · cases j <;> exact .refl _

theorem readEnds (x d : Expr) : Conv (atTarget x (read x d)) (atInput x d) := by
  apply Conv.pack (.refl _)
  · exact .trans (.one (.trans (.one .snd) .fst)) (readAxis x d false)
  · exact .trans (.one (.trans (.one (.trans (.one .snd) .snd)) .fst)) (readAxis x d true)

theorem mapEnds (x d : Expr) : Conv (twice (q x) (map x) d) (.two .app (p x) d) := by
  have h := (readEnds (.var 1) (.var 0)).subst (atInputs x d)
  rw [sub_atTarget,sub_atInput] at h
  exact .trans (.two (.refl _) (beta x d))
    (.trans (qBeta x (view x d)) (.trans h (pBeta x d).symm))

def constantPath (x : Expr) :=
  Expr.bind .lam (input x) (.one .refl (Display.eval (p x)))

theorem commutes (hx : Judges Γ x (.univ 1)) :
    Judges Γ (constantPath x) (Specified.commutes (input x) (p x) (q x) (map x)) := by
  have e := ((pTyped hx).wkFn (input x)).applyFn .here
  have t := Judges.ident ((endsTyped hx).wk (input x))
    (((qTyped hx).wkFn (input x)).applyFn (((mapTyped hx).wkFn (input x)).applyFn .here)) e
  have h : Conv (twice ((q x).wk 0) ((map x).wk 0) (.var 0)) (Display.eval (p x)) := by
    simp only [Display.eval,wk_subst,sub_q,sub_map,sub_p]
    exact mapEnds _ _
  exact .lam (inputTyped hx) ((Judges.refl e).conv t (.two h.symm (.refl _)))
end RSTT.FlatParameters.Derivation.Diagram38.Fibers
