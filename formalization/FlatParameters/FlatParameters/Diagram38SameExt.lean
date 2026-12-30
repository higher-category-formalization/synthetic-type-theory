import FlatParameters.Diagram38SameLift

/-! Uniqueness of the two names and preservation permits lifting through the first projection. -/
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
def records (x : Expr) := x.fn arrowType
def tests (x : Expr) := Expr.bind .lam (records x) (data (x.wk 0) (.var 0))
def total (x : Expr) := Display.total (records x) (tests x)

variable {Γ : Env} {x : Expr}
theorem wk (x : Expr) : (target x).wk 0 = target (x.wk 0) := by simp only [wk_subst,sub_target]
theorem recordsTyped (hx : Judges Γ x (.univ 1)) : Judges Γ (records x) (.univ 1) :=
  hx.fn (arrowTypeTyped Γ)
theorem here (Γ : Env) (x : Expr) :
    Judges (Γ.bind (records x)) (.var 0) ((x.wk 0).fn arrowType) := by
  rw [← Change.arrowWk]; exact .here
theorem typed (hx : Judges Γ x (.univ 1)) :
    Judges Γ (tests x) ((records x).fn (.univ 1)) :=
  .lam (recordsTyped hx) (dataTyped (hx.wk _) (here Γ x))
theorem unique (hx : Judges Γ x (.univ 1)) :
    ∃ z, Judges Γ z (Test.pointwise (records x) (tests x)) := by
  have h := hx.wk (records x)
  have k := here Γ x
  have u := MarkedNames.uniqueTyped (by decide) h (sourceTyped h k) (destTyped h k) (arrowTyped h k)
  have t := Test.propTyped (Display.evalTyped (typed hx))
  have r : Conv (Test.prop (Display.eval (tests x))) (Test.prop (data (x.wk 0) (.var 0))) := by
    have e := MarkedRows.bodyBeta (records x) (data (x.wk 0) (.var 0))
    exact .bind e (.bind (convWk e) (.refl _))
  exact ⟨_,.lam (recordsTyped hx) (u.conv t r.symm)⟩

theorem principleTyped (hx : Judges Γ x (.univ 1)) :
    Judges Γ (principle (target x)) (.univ 1) := by
  have t := targetTyped hx
  let u := target x
  have a := Judges.here (Γ:=Γ) (a:=target x)
  rw [wk] at a
  have b := a.wk (target (x.wk 0))
  rw [wk] at b
  have c := Judges.here (Γ:=Γ.bind u) (a:=target (x.wk 0))
  rw [wk] at c
  have s := (hx.wk u).wk (target (x.wk 0))
  rw [principle,wk]
  exact .pi t (.pi (targetTyped (hx.wk u))
    ((Judges.ident (recordsTyped s) b.fst c.fst).fn (Judges.ident (targetTyped s) b c)))

theorem totalBeta (x : Expr) : Conv (total x) (target x) :=
  .bind (.refl _) (MarkedRows.bodyBeta _ _)
theorem pathRule (hx : Judges Γ x (.univ 1)) :
    ∃ z, Judges Γ z (principle (target x)) := by
  obtain ⟨_,k⟩ := unique hx
  have p := (lift (recordsTyped hx) (typed hx)).applyFn k
  have e := totalBeta x
  exact ⟨_,p.conv (principleTyped hx) (.bind e (.bind (convWk e) (.refl _)))⟩
end Equality

theorem targetExt {Γ : Env} {x q r p : Expr} (hx : Judges Γ x (.univ 1))
    (hq : Judges Γ q (target x)) (hr : Judges Γ r (target x))
    (hp : Judges Γ p (.two .ident (.one .fst q) (.one .fst r))) :
    ∃ e, Judges Γ e (.two .ident q r) := by
  obtain ⟨_,k⟩ := Equality.pathRule hx
  exact ⟨_,Equality.apply k hq hr hp⟩
end RSTT.FlatParameters.Derivation.Diagram38
