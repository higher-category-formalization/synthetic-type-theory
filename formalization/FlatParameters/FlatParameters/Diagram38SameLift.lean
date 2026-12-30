import FlatParameters.Diagram38Same
import FlatParameters.MarkedNames

/-! A path of underlying diagrams lifts through the propositional data of the target. -/
namespace RSTT.FlatParameters.Derivation.Diagram38
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
open GlueLift (Preserves)
open Glue36
open Glue36.Applied (args)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Equality
open FlatParameters.Directed (principle)
def detail (a p : Expr) := (Test.pointwise a p).fn (principle (Display.total a p))
def rule (a : Expr) := Expr.bind .pi (a.fn (.univ 1)) (detail (a.wk 0) (.var 0))

theorem sub_principle (s : Sub) (a : Expr) : sub s (principle a) = principle (sub s a) := by
  simp only [principle,sub,sub_fn,sub_wk]; rfl
theorem sub_detail (s : Sub) (a p : Expr) :
    sub s (detail a p) = detail (sub s a) (sub s p) := by
  rw [detail,sub_fn,Test.sub_pointwise,sub_principle,Display.sub_total]; rfl
theorem sub_rule (s : Sub) (a : Expr) : sub s (rule a) = rule (sub s a) := by
  simp only [rule,sub,sub_fn,sub_detail,sub_wk]; rfl

variable {Γ : Env} {a p u v h e : Expr}
theorem lift (ha : Judges Γ a (.univ 1)) (hp : Judges Γ p (a.fn (.univ 1))) :
    Judges Γ (evaluate (shift 1 LiftPath.proof.read) a p) (detail a p) := by
  have k : Judges Γ (shift 1 LiftPath.proof.read) (.bind .pi (.univ 1) (rule (.var 0))) :=
    LiftPath.checked.closed 1 Γ
  have t := k.app ha
  rw [← sub_replace,sub_rule] at t
  change Judges Γ _ (rule a) at t
  have z := t.app hp
  rw [← sub_replace,sub_detail,sub_replace,Expr.sub_wk] at z
  exact z

theorem apply {k : Expr} (hk : Judges Γ k (principle a)) (hu : Judges Γ u a)
    (hv : Judges Γ v a) (he : Judges Γ e (.two .ident (.one .fst u) (.one .fst v))) :
    Judges Γ (.two .app (evaluate k u v) e) (.two .ident u v) := by
  have t := hk.app hu
  rw [Expr.subst,Expr.sub_wk,← sub_replace,sub_fn] at t
  have z := t.app hv
  change Judges Γ _ (Expr.subst 0 v
    ((Expr.two .ident (.one .fst (u.wk 0)) (.one .fst (.var 0))).fn
      (.two .ident (u.wk 0) (.var 0)))) at z
  rw [← sub_replace,sub_fn] at z
  simp only [sub_replace,Expr.subst,Expr.sub_wk] at z
  exact z.applyFn he
end Equality
end RSTT.FlatParameters.Derivation.Diagram38
