import FlatParameters.Triangle39Return
import FlatParameters.Glue36ClassifiedAxes
import FlatParameters.TotalCriterion

/-! The upper comparison is transport in the original triangular family along a path from (i ∨ 1,1) to (1 ∨ 1,1). The input at each height is the actual restriction used in Lemma 36. -/
namespace RSTT.FlatParameters.Derivation.Triangle39
open TT
open RelativeGluing (Product sub_Product productTyped)
open Triangle (I shape first second shapeTyped)
set_option maxRecDepth 32000
set_option maxHeartbeats 3400000
set_option pp.maxSteps 1500
variable {Γ : Env} {x u a b i j z t p : Expr}
open RelativeGluing (Map sub_Map)
open Glue36.Applied (args dest)
open MarkedRows (pulled)
def topWitness (i : Expr) :=
  concat 0 shape (coordinates i hi) (coordinates (join i hi) hi) (coordinates hi hi)
    (.two .app projectPath (coordinates i hi))
    (.two .ap (across hi) (.two .app GluingHorn.capped i))
theorem topWitnessTyped (ht : Judges Γ t I) :
    Judges Γ (topWitness t) (.two .ident (coordinates t hi) (coordinates hi hi)) := by
  have h : Judges Γ hi I := .basic .hi
  have c := coordinatesTyped ht h
  have j := joinTyped ht h
  have o := coordinatesTyped j h
  have y := coordinatesTyped h h
  have l := (retractionAt c).conv (.ident (shapeTyped Γ) c o)
    (.two (.refl _) (.two (.two (.refl _) (firstBeta _ _)) (secondBeta _ _)))
  have r := ((acrossTyped h).ap j h ((GluingHorn.cappedTyped Γ).app ht)).conv
    (.ident (shapeTyped Γ) o y) (.two (acrossBeta _ _) (acrossBeta _ _))
  exact (shapeTyped Γ).concat c o y l r

def a₂ (x a : Expr) := Expr.bind .lam x
  (.two .app (a.wk 0) (point (x.wk 0) (.var 0) (coordinates hi hi)))
def branch (x a u : Expr) := Expr.bind .lam shape
  (.two .app (a.wk 0) (point (x.wk 0) (u.wk 0) (.var 0)))
def move (x a u i z : Expr) :=
  Display.carry 0 shape (branch x a u) (coordinates i hi) z (coordinates hi hi) (topWitness i)
def shiftAt (x a u i : Expr) :=
  Expr.bind .lam (.two .app (branch x a u) (coordinates i hi))
    (move (x.wk 0) (a.wk 0) (u.wk 0) (i.wk 0) (.var 0))
def shift (x a : Expr) := Expr.bind .lam (Product x)
  (shiftAt (x.wk 0) (a.wk 0) (.one .fst (.var 0)) (.one .snd (.var 0)))
def stage (x a w : Expr) := args (Product x) (pull x a) w
def lowRow (x a : Expr) := Glue36.Applied.source (stage x a (.var 0))
def highRow (x a : Expr) := dest (stage x a (.var 0))

theorem sourceEq (x a w : Expr) : Glue36.Applied.source (stage x a w) = lowRow x a := rfl
theorem destEq (x a w : Expr) : dest (stage x a w) = highRow x a := rfl
theorem sub_topWitness (s : Sub) (i : Expr) :
    sub s (topWitness i) = topWitness (sub s i) := by
  simp only [topWitness,concat_sub,join,evaluate,sub_coordinates,sub,
    constSub _ (projectPathTyped .empty),constSub _ (GluingHorn.cappedTyped .empty),
    constSub _ (acrossTyped (Γ:=.empty) (t:=hi) (.basic .hi))]
  rfl
theorem sub_a₂ (s : Sub) (x a : Expr) :
    sub s (a₂ x a) = a₂ (sub s x) (sub s a) := by
  simp only [a₂,sub,sub_point,sub_wk,sub_coordinates]
  rfl
theorem sub_branch (s : Sub) (x a u : Expr) :
    sub s (branch x a u) = branch (sub s x) (sub s a) (sub s u) := by
  simp only [branch,sub,sub_point,sub_wk]; rfl
theorem sub_move (s : Sub) (x a u i z : Expr) :
    sub s (move x a u i z) = move (sub s x) (sub s a) (sub s u) (sub s i) (sub s z) := by
  rw [move,Display.sub_carry,sub_branch,sub_topWitness,sub_coordinates,sub_coordinates]
  rfl
theorem sub_shiftAt (s : Sub) (x a u i : Expr) :
    sub s (shiftAt x a u i) = shiftAt (sub s x) (sub s a) (sub s u) (sub s i) := by
  simp only [shiftAt,sub,sub_move,sub_wk,sub_branch,sub_coordinates]; rfl
theorem sub_shift (s : Sub) (x a : Expr) :
    sub s (shift x a) = shift (sub s x) (sub s a) := by
  simp only [shift,sub,sub_Product,sub_shiftAt,sub_wk]; rfl
theorem a₂Beta (x a u : Expr) :
    Conv (.two .app (a₂ x a) u) (.two .app a (point x u (coordinates hi hi))) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub,sub_point,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk,sub_coordinates]
  exact .refl _
theorem branchBeta (x a u t : Expr) :
    Conv (.two .app (branch x a u) t) (.two .app a (point x u t)) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub,sub_point,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk,
    sub_replace,Expr.sub_wk]
  exact .refl _
theorem shiftAtBeta (x a u i z : Expr) :
    Conv (.two .app (shiftAt x a u i) z) (move x a u i z) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub_move,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk,
    sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk]
  exact .refl _
theorem shiftPoint (x a z : Expr) :
    Conv (.two .app (shift x a) z) (shiftAt x a (.one .fst z) (.one .snd z)) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub_shiftAt,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk]
  exact .refl _
theorem shiftBeta (x a u i z : Expr) :
    Conv (evaluate (shift x a) (.pack (Product x) u i) z) (move x a u i z) := by
  refine .trans (.two (shiftPoint _ _ _) (.refl _)) ?_
  let s := MarkedRows.fourArgs x a (.one .fst (.pack (Product x) u i)) (.one .snd (.pack (Product x) u i))
  have e := convSub (s:=s) (t:=MarkedRows.fourArgs x a u i)
    (by intro n; match n with
        | 0 => exact .snd
        | 1 => exact .fst
        | 2 | 3 | _+4 => exact .refl _) (shiftAt (.var 3) (.var 2) (.var 1) (.var 0))
  rw [sub_shiftAt,sub_shiftAt] at e
  exact
    (.trans (.two e (.refl _)) (shiftAtBeta _ _ _ _ _))

end RSTT.FlatParameters.Derivation.Triangle39
