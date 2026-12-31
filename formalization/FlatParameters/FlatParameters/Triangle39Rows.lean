import FlatParameters.Triangle39Height
import FlatParameters.Glue36Classified

/-! Restrict the original coherent choice to the two short sides, with the first already expressed as the source row of the extended square. -/
namespace RSTT.FlatParameters.Derivation.Triangle39
open TT
open RelativeGluing (Product sub_Product productTyped)
open Triangle (I shape first second shapeTyped)
set_option maxRecDepth 32000
set_option maxHeartbeats 3400000
set_option pp.maxSteps 1500
variable {Γ : Env} {x u a b i j z t p : Expr}
open RelativeGluing (Map sub_Map)
open Glue36
variable {w v h : Expr}
def bottomAxis (x : Expr) := Expr.bind .lam (Product x)
  (point (x.wk 0) (.one .fst (.var 0)) (coordinates (.one .snd (.var 0)) lo))
def rightAxis (x : Expr) := Expr.bind .lam (Product x)
  (point (x.wk 0) (.one .fst (.var 0)) (coordinates hi (.one .snd (.var 0))))
def rightRow (x a : Expr) := Expr.bind .lam (Product x) (.two .app (a.wk 0)
  (point (x.wk 0) (.one .fst (.var 0)) (coordinates hi (.one .snd (.var 0)))))
def w₀ (x w : Expr) := Cocart.restrict 1 (Product x) (bottomAxis x) w
def w₁ (x w : Expr) := Cocart.restrict 1 (Product x) (rightAxis x) w
def g (x a v : Expr) := Applied.alpha (Applied.args x (rightRow x a) v)
def mid (x a : Expr) := Applied.dest (Applied.args x (lowRow x a) (.var 0))

theorem midEq (x a v w : Expr) :
    Applied.dest (Applied.args x (Applied.source (stage x a w)) v) = mid x a := rfl
theorem sub_bottomAxis (s : Sub) (x : Expr) :
    sub s (bottomAxis x) = bottomAxis (sub s x) := by
  simp only [bottomAxis,sub,sub_Product,sub_point,sub_coordinates,sub_wk]; rfl
theorem sub_rightAxis (s : Sub) (x : Expr) :
    sub s (rightAxis x) = rightAxis (sub s x) := by
  simp only [rightAxis,sub,sub_Product,sub_point,sub_coordinates,sub_wk]; rfl
theorem sub_rightRow (s : Sub) (x a : Expr) :
    sub s (rightRow x a) = rightRow (sub s x) (sub s a) := by
  simp only [rightRow,sub,sub_Product,sub_point,sub_coordinates,sub_wk]; rfl
theorem rightRowBeta (x a z : Expr) :
    Conv (.two .app (rightRow x a) z)
      (.two .app a (point x (.one .fst z) (coordinates hi (.one .snd z)))) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub,sub_point,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk,sub_coordinates]
  exact .refl _
theorem rightAxisBeta (x z : Expr) :
    Conv (.two .app (rightAxis x) z)
      (point x (.one .fst z) (coordinates hi (.one .snd z))) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub_point,sub_replace,Expr.sub_wk,sub_coordinates]
  exact .refl _
theorem bottomAxisBeta (x z : Expr) :
    Conv (.two .app (bottomAxis x) z)
      (point x (.one .fst z) (coordinates (.one .snd z) lo)) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub_point,sub_replace,Expr.sub_wk,sub_coordinates]
  exact .refl _

theorem lowFormula (x a : Expr) : lowRow x a = Expr.bind .lam (Product x)
    (.two .app ((pull x a).wk 0) (.pack (square (x.wk 0)) (.var 0) lo)) := by
  change Expr.bind .lam (Product x) (.two .app ((pull x a).wk 0)
    (.pack (Product ((Product x).wk 0)) (.var 0) lo)) = _
  rw [wk_subst (Product x),sub_Product,← wk_subst]
  rfl
theorem highFormula (x a : Expr) : highRow x a = Expr.bind .lam (Product x)
    (.two .app ((pull x a).wk 0) (.pack (square (x.wk 0)) (.var 0) hi)) := by
  change Expr.bind .lam (Product x) (.two .app ((pull x a).wk 0)
    (.pack (Product ((Product x).wk 0)) (.var 0) hi)) = _
  rw [wk_subst (Product x),sub_Product,← wk_subst]
  rfl
theorem sub_lowRow (s : Sub) (x a : Expr) :
    sub s (lowRow x a) = lowRow (sub s x) (sub s a) := by
  simp only [lowFormula,sub,sub_Product,sub_square,sub_wk,sub_pull]; rfl
theorem sub_highRow (s : Sub) (x a : Expr) :
    sub s (highRow x a) = highRow (sub s x) (sub s a) := by
  simp only [highFormula,sub,sub_Product,sub_square,sub_wk,sub_pull]; rfl
theorem levelBeta (x a z t : Expr) :
    Conv (.two .app (pull x a) (.pack (square x) z t))
      (.two .app a (point x (.one .fst z) (coordinates (.one .snd z) t))) :=
  .trans (afterBeta _ _ _ _) (.two (.refl _) (.trans (retractBeta _ _)
    (.pack (.refl _) (.one .fst) (.two (.two (.refl _) (.one .fst)) .snd))))
theorem lowRowBeta (x a z : Expr) :
    Conv (.two .app (lowRow x a) z)
      (.two .app a (point x (.one .fst z) (coordinates (.one .snd z) lo))) := by
  rw [lowFormula]
  refine .trans .beta ?_
  rw [← sub_replace,sub,sub,sub_square,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk]
  exact levelBeta _ _ _ _
theorem highRowBeta (x a z : Expr) :
    Conv (.two .app (highRow x a) z)
      (.two .app a (point x (.one .fst z) (coordinates (.one .snd z) hi))) := by
  rw [highFormula]
  refine .trans .beta ?_
  rw [← sub_replace,sub,sub,sub_square,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk]
  exact levelBeta _ _ _ _

end RSTT.FlatParameters.Derivation.Triangle39
