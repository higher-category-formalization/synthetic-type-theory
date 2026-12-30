import FlatParameters.Diagram38Typing
import FlatParameters.MarkedData

/-! The target is a dependent pair over the family of arrow codes. -/
namespace RSTT.FlatParameters.Derivation.Diagram38
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
open GlueLift (Preserves)
open Glue36
open Glue36.Applied (args)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def data (x r : Expr) := MarkedNames.data x (source x r) (dest x r) (arrow x r)
def target (x : Expr) := Expr.bind .sigma (x.fn arrowType) (data (x.wk 0) (.var 0))
def package (x r h : Expr) := Expr.pack (target x) r h

theorem sub_data (s : Sub) (x r : Expr) : sub s (data x r) = data (sub s x) (sub s r) := by
  simp only [data,MarkedNames.sub_data,sub_source,sub_dest,sub_arrow]
theorem sub_target (s : Sub) (x : Expr) : sub s (target x) = target (sub s x) := by
  simp only [target,sub,sub_fn,sub_data,sub_wk]; rfl
theorem sub_package (s : Sub) (x r h : Expr) :
    sub s (package x r h) = package (sub s x) (sub s r) (sub s h) := by
  simp only [package,sub,sub_target]
theorem dataAt (x r : Expr) : Expr.subst 0 r (data (x.wk 0) (.var 0)) = data x r := by
  rw [← sub_replace,sub_data,sub_replace,Expr.sub_wk]
  rfl
variable {Γ : Env} {x r h q : Expr}

theorem dataTyped (hx : Judges Γ x (.univ 1)) (hr : Judges Γ r (x.fn arrowType)) :
    Judges Γ (data x r) (.univ 1) :=
  MarkedNames.dataTyped (by decide) hx (sourceTyped hx hr) (destTyped hx hr) (arrowTyped hx hr)
theorem targetTyped (hx : Judges Γ x (.univ 1)) : Judges Γ (target x) (.univ 1) := by
  have h := Judges.here (Γ:=Γ) (a:=x.fn arrowType)
  rw [wk_fn] at h
  exact .sigma (hx.fn (arrowTypeTyped Γ)) (dataTyped (hx.wk _) h)
theorem packTyped (hx : Judges Γ x (.univ 1)) (hr : Judges Γ r (x.fn arrowType))
    (hh : Judges Γ h (data x r)) : Judges Γ (package x r h) (target x) :=
  .pack (targetTyped hx) hr (by rw [dataAt]; exact hh)
theorem recordOf (hq : Judges Γ q (target x)) : Judges Γ (.one .fst q) (x.fn arrowType) :=
  hq.fst
theorem dataOf (hq : Judges Γ q (target x)) :
    Judges Γ (.one .snd q) (data x (.one .fst q)) := by
  have h := hq.snd
  rw [dataAt] at h
  exact h
end RSTT.FlatParameters.Derivation.Diagram38
