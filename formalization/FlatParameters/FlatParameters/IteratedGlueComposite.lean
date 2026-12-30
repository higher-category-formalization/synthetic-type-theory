import FlatParameters.IteratedGluePull

/-! Pointwise composition and its action on sections of a line. -/
namespace RSTT.FlatParameters.Derivation.IteratedGlue
open TT
open LICS.Mode
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

open RelativeGluing (Map sub_Map Product sub_Product productTyped Glue glueTyped sub_Glue)
open GlueLift (Preserves)
open Glue36.Applied (subPreserves)
open Promotion.DiagramTest (P pTyped)
variable {Γ : Env} {x y a b c f g h u v w t k z : Expr} {i j : Nat}

def comp (x a g f : Expr) :=
  Expr.bind .lam x (after (Display.eval a) (Display.eval g) (Display.eval f))
theorem sub_comp (s : Sub) (x a g f : Expr) :
    sub s (comp x a g f) = comp (sub s x) (sub s a) (sub s g) (sub s f) := by
  simp only [comp,sub,sub_after,Display.eval,sub_wk]; rfl
theorem wk_comp (x a g f : Expr) :
    (comp x a g f).wk 0 = comp (x.wk 0) (a.wk 0) (g.wk 0) (f.wk 0) := by
  simp only [wk_subst,sub_comp]
theorem compTyped (hx : Judges Γ x (.univ i)) (ha : Judges Γ a (x.fn (.univ 0)))
    (hf : Judges Γ f (Map x a b)) (hg : Judges Γ g (Map x b c)) :
    Judges Γ (comp x a g f) (Map x a c) :=
  .lam hx ((Display.evalTyped ha).after (RelativeGluing.mapping (wkMap hg _) .here)
    (RelativeGluing.mapping (wkMap hf _) .here))

theorem compAt (x a g f z : Expr) :
    Conv (.two .app (comp x a g f) z)
      (after (.two .app a z) (.two .app g z) (.two .app f z)) := by
  apply Conv.trans .beta
  rw [← sub_replace,sub_after,sub_replace,sub_replace,sub_replace,
    Display.evalBeta,Display.evalBeta,Display.evalBeta]
  exact .refl _
theorem compBeta (x a g f z t : Expr) :
    Conv (evaluate (comp x a g f) z t)
      (.two .app (.two .app g z) (evaluate f z t)) :=
  .trans (.two (compAt x a g f z) (.refl _)) (afterBeta _ _ _ _)

theorem compLine (x a g f v : Expr) :
    Conv (after I (comp x a g f) v) (comp I (after I a v) (after I g v) (after I f v)) := by
  apply Conv.bind (.refl _)
  rw [wk_comp]
  have k (w : Expr) : Conv (Display.eval (after I w v))
      (.two .app (w.wk 0) (Display.eval v)) := MarkedRows.bodyBeta _ _
  refine .trans (compAt _ _ _ _ _) (.symm ?_)
  exact .bind (k _) (.two (convWk (k _)) (.two (convWk (k _)) (.refl _)))

theorem compSection (a g f t : Expr) :
    Conv (applied (comp I a g f) t) (applied g (applied f t)) :=
  .bind (.refl _) (.trans (.two (MarkedRows.bodyBeta _ _) (.refl _))
    (.trans (afterBeta _ _ _ _) (.two (.refl _) (MarkedRows.bodyBeta _ _).symm)))

theorem onSection (hu : Judges Γ u (preservesLine a b f)) (ht : Judges Γ t (rows a)) :
    Judges Γ (.two .app u t) ((marks a t).fn (marks b (applied f t))) := by
  have z := hu.app ht
  rw [← sub_replace,sub_fn,sub_marks,sub_marks,sub_applied] at z
  simp only [sub_replace,Expr.sub_wk] at z
  exact z
end RSTT.FlatParameters.Derivation.IteratedGlue
