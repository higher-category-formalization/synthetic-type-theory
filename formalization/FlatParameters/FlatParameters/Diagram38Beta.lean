import FlatParameters.Diagram38Code

/-! Read the endpoint families and the chosen vertical transport from the record. -/
namespace RSTT.FlatParameters.Derivation.Diagram38
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
open GlueLift (Preserves)
open Glue36
open Glue36.Applied (args)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


theorem RBeta (x a b f z : Expr) :
    Conv (.two .app (R x a b f) z)
      (record (.two .app a z) (.two .app b z) (.two .app f z)) := by
  have c : Conv (.two .app (R x a b f) z)
      (sub (replaceAt 0 z) (record (Display.eval a) (Display.eval b) (Display.eval f))) := by
    rw [sub_replace]
    exact .beta
  rw [sub_record,sub_replace,sub_replace,sub_replace,
    Display.evalBeta,Display.evalBeta,Display.evalBeta] at c
  exact c

def template := R (Open.x 3) (Open.left 3) (Open.right 3) (Open.α 3)
theorem sub_template (x a w : Expr) : sub (args x a w) template = decode x a w := by
  rw [template,sub_R]
  rfl
theorem left : Conv (source (Open.x 3) template) (Open.left 3) :=
  .bind (.refl _) (.trans (.one .beta) (.trans .fst .beta))
theorem right : Conv (dest (Open.x 3) template) (Open.right 3) :=
  .bind (.refl _) (.trans (.one (.one .beta)) (.trans (.one .snd) (.trans .fst .beta)))
theorem move : Conv (arrow (Open.x 3) template) (Open.α 3) :=
  .bind (.refl _) (.trans (.one (.one .beta)) (.trans (.one .snd) (.trans .snd .beta)))

theorem sourceBeta (x a w : Expr) :
    Conv (source x (decode x a w)) (Applied.source (args x a w)) := by
  have p := left.subst (args x a w)
  rw [sub_source,sub_template] at p
  exact p
theorem destBeta (x a w : Expr) :
    Conv (dest x (decode x a w)) (Applied.dest (args x a w)) := by
  have p := right.subst (args x a w)
  rw [sub_dest,sub_template] at p
  exact p
theorem arrowBeta (x a w : Expr) :
    Conv (arrow x (decode x a w)) (Applied.alpha (args x a w)) := by
  have p := move.subst (args x a w)
  rw [sub_arrow,sub_template] at p
  exact p
end RSTT.FlatParameters.Derivation.Diagram38
