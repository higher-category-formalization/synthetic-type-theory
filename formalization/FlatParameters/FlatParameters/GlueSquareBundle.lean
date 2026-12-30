import FlatParameters.GlueSquareRebuild
import FlatParameters.IteratedGlue

namespace RSTT.FlatParameters.Derivation.GlueSquares
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000

open RelativeGluing (Map Glue Product mapping sub_Map productTyped glueTyped)
open Diagram38 (R RTyped record)
open TotalContraction (onTotal eachAt testAt)
variable {Γ : Env} {x a b c d f g h k u v p z : Expr}

open GlueLift (Preserves)
open TotalContraction (wkMap sub_projection projectionTyped)
open Products (pairOf pairTyped)
variable {l m n w y : Expr}

def tests (x a b f : Expr) := pairOf (Preserves x a b f) (onTotal x a b f)
def maps (x a b : Expr) :=
  Expr.bind .sigma (Map x a b) (tests (x.wk 0) (a.wk 0) (b.wk 0) (.var 0))
def certify (x a b f l m : Expr) := Expr.pack (maps x a b) f (.pack (tests x a b f) l m)

theorem sub_tests (s : Sub) (x a b f : Expr) :
    sub s (tests x a b f) = tests (sub s x) (sub s a) (sub s b) (sub s f) := by
  simp only [tests,Products.sub_pairOf,Glue36.Applied.subPreserves,onTotal,sub_invertible,
    Display.sub_total,sub_projection]
theorem sub_maps (s : Sub) (x a b : Expr) :
    sub s (maps x a b) = maps (sub s x) (sub s a) (sub s b) := by
  simp only [maps,sub,sub_Map,sub_tests,sub_wk]; rfl
theorem testsAt (x a b f : Expr) :
    Expr.subst 0 f (tests (x.wk 0) (a.wk 0) (b.wk 0) (.var 0)) = tests x a b f := by
  rw [← sub_replace,sub_tests]
  simp only [sub_replace,Expr.sub_wk]; rfl

variable (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
include hx ha hb

theorem mapsTyped : Judges Γ (maps x a b) (.univ 1) := by
  have i : Judges Γ (Map x a b) (.univ 1) :=
    .pi hx ((Display.evalTyped ha).fn (Display.evalTyped hb))
  have f := Judges.here (Γ:=Γ) (a:=Map x a b)
  rw [wk_subst,sub_Map] at f
  simp only [← wk_subst] at f
  have r := hx.wk (Map x a b)
  have s := ha.wkFn (Map x a b)
  have t := hb.wkFn (Map x a b)
  exact .sigma i (pairTyped (IteratedGlue.preservesTyped r s t f)
    (invertibleTyped (Display.totalTyped r s) (Display.totalTyped r t) (projectionTyped r s t f)))

theorem certifyTyped (hf : Judges Γ f (Map x a b)) (hl : Judges Γ l (Preserves x a b f))
    (hm : Judges Γ m (onTotal x a b f)) :
    Judges Γ (certify x a b f l m) (maps x a b) :=
  .pack (mapsTyped hx ha hb) hf (by
    rw [testsAt]
    exact Cocart.putTyped (IteratedGlue.preservesTyped hx ha hb hf)
      (invertibleTyped (Display.totalTyped hx ha) (Display.totalTyped hx hb) (projectionTyped hx ha hb hf)) hl hm)
omit hx ha hb in
theorem read (hw : Judges Γ w (maps x a b)) : Judges Γ (.one .snd w) (tests x a b (.one .fst w)) := by
  have h := hw.snd
  rw [testsAt] at h
  exact h

end RSTT.FlatParameters.Derivation.GlueSquares
