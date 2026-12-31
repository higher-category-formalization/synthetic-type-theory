import FlatParameters.Triangle39Shift
import FlatParameters.MarkedData

/-! The short edges inherit the original local choices. The right edge starts at the actual destination of the lower row. -/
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
open MarkedRows (fstPoint)

theorem src (x f w : Expr) :
    Applied.source (Applied.args x f w) =
      Expr.bind .lam x (.two .app (f.wk 0) (.pack (Product (x.wk 0)) (.var 0) lo)) := rfl
theorem dst (x f w : Expr) :
    Applied.dest (Applied.args x f w) =
      Expr.bind .lam x (.two .app (f.wk 0) (.pack (Product (x.wk 0)) (.var 0) hi)) := rfl
theorem wkRight (x a : Expr) :
    (rightRow x a).wk 0 = rightRow (x.wk 0) (a.wk 0) := by
  simp only [wk_subst,sub_rightRow]
theorem sub_mid (s : Sub) (x a : Expr) :
    sub s (mid x a) = mid (sub s x) (sub s a) := by
  simp only [mid,dst,sub,sub_Product,sub_lowRow,sub_wk]; rfl

theorem startRight (x a w : Expr) :
    Conv (Applied.source (Applied.args x (rightRow x a) w)) (mid x a) := by
  rw [src,mid,dst,wkRight,wkLow]
  refine .bind (.refl _) (.trans (rightRowBeta _ _ _) (.trans ?_ (lowRowBeta _ _ _).symm))
  exact .two (.refl _) (.pack (.refl _) (.trans .fst (.symm .fst))
    (.two (.two (.refl _) (.symm .snd)) .snd))
theorem endRight (x a w : Expr) :
    Conv (Applied.dest (Applied.args x (rightRow x a) w)) (a₂ x a) := by
  rw [dst,wkRight]
  exact .bind (.refl _) (.trans (rightRowBeta _ _ _)
    (.two (.refl _) (.pack (.refl _) .fst (.two (.refl _) .snd))))
theorem lowAfter (x a : Expr) :
    Conv (lowRow x a) (after (Product x) a (bottomAxis x)) := by
  rw [lowFormula,wkPull]
  refine .bind (.refl _) (.trans (levelBeta _ _ _ _) (.two (.refl _) ?_))
  rw [wk_subst (bottomAxis x),sub_bottomAxis,← wk_subst]
  exact (bottomAxisBeta _ _).symm
theorem rightAfter (x a : Expr) :
    Conv (rightRow x a) (after (Product x) a (rightAxis x)) := by
  refine .bind (.refl _) (.two (.refl _) ?_)
  rw [wk_subst (rightAxis x),sub_rightAxis,← wk_subst]
  exact (rightAxisBeta _ _).symm

variable (hx : Judges Γ x (.univ 1))
include hx

theorem bottomAxisTyped : Judges Γ (bottomAxis x) ((Product x).fn (base x)) := by
  have z := fstPoint Γ x
  rw [Expr.fn,wkBase]
  exact .lam (productTyped hx) (pointTyped (hx.wk _) z.fst (coordinatesTyped z.snd (.basic .lo)))
theorem rightAxisTyped : Judges Γ (rightAxis x) ((Product x).fn (base x)) := by
  have z := fstPoint Γ x
  rw [Expr.fn,wkBase]
  exact .lam (productTyped hx) (pointTyped (hx.wk _) z.fst (coordinatesTyped (.basic .hi) z.snd))

variable (ha : Judges Γ a ((base x).fn (.univ 0)))
include ha

theorem rightRowTyped : Judges Γ (rightRow x a) ((Product x).fn (.univ 0)) := by
  have z := fstPoint Γ x
  exact .lam (productTyped hx) ((wkFamily ha _).applyFn
    (pointTyped (hx.wk _) z.fst (coordinatesTyped (.basic .hi) z.snd)))
theorem midTyped : Judges Γ (mid x a) (x.fn (.univ 0)) := by
  rw [mid,dst,wkLow]
  exact .lam hx ((lowRowTyped (hx.wk _) (wkFamily ha _)).applyFn
    (Cocart.putTyped (hx.wk _) (.basic .interval) .here (.basic .hi)))
theorem w₀Typed (hw : Judges Γ w (Categories.coherent (base x) a)) :
    Judges Γ (w₀ x w) (Categories.coherent (Product x) (lowRow x a)) :=
  MarkedRows.reindexTest 1 (baseTyped hx) (productTyped hx) (Categories.liftsTyped Γ)
    ha (bottomAxisTyped hx) (lowRowTyped hx ha) (lowAfter _ _) hw
theorem w₁Typed (hw : Judges Γ w (Categories.coherent (base x) a)) :
    Judges Γ (w₁ x w) (Categories.coherent (Product x) (rightRow x a)) :=
  MarkedRows.reindexTest 1 (baseTyped hx) (productTyped hx) (Categories.liftsTyped Γ)
    ha (rightAxisTyped hx) (rightRowTyped hx ha) (rightAfter _ _) hw
theorem rightFour (hu : Judges Γ u (Categories.four (base x) a)) :
    ∃ k, Judges Γ k (Categories.four (Product x) (rightRow x a)) :=
  MarkedRows.reindexFour (baseTyped hx) (productTyped hx) ha (rightAxisTyped hx)
    (rightRowTyped hx ha) (rightAfter _ _) hu
theorem lowFour (hu : Judges Γ u (Categories.four (base x) a)) :
    ∃ k, Judges Γ k (Categories.four (Product x) (lowRow x a)) :=
  MarkedRows.reindexFour (baseTyped hx) (productTyped hx) ha (bottomAxisTyped hx)
    (lowRowTyped hx ha) (lowAfter _ _) hu

theorem gTyped (hv : Judges Γ v (Categories.coherent (Product x) (rightRow x a))) :
    Judges Γ (g x a v) (Map x (mid x a) (a₂ x a)) := by
  have d := Applied.alphaTyped (Applied.assigned hx (rightRowTyped hx ha) hv)
  refine d.conv (.pi hx ((Display.evalTyped (midTyped hx ha)).fn
    (Display.evalTyped (a₂Typed hx ha)))) ?_
  exact .bind (.refl _) (.bind (.two (convWk (startRight x a v)) (.refl _))
    (convWk (.two (convWk (endRight x a v)) (.refl _))))

end RSTT.FlatParameters.Derivation.Triangle39
