import FlatParameters.Edge38Line
import FlatParameters.Diagram38Contraction

/-! Currying a cylinder uses the product path on one composite and typed
function eta on the other. Neither is a judgmental eta conversion. -/
namespace RSTT.FlatParameters.Derivation.Edge38.Cylinder
open TT
open RelativeGluing (Product productTyped sub_Product)
open Triangle (I)
set_option maxRecDepth 33000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 1300

def sampled (m p : Expr) := evaluate m (.one .fst p) (.one .snd p)
def flatten (x m : Expr) := Expr.bind .lam (Product x) (sampled (m.wk 0) (.var 0))
def expand (x d : Expr) := Expr.bind .lam x (line (x.wk 0) (d.wk 0) (.var 0))
def U (x y : Expr) := Expr.bind .lam (x.fn y.power) (flatten (x.wk 0) (.var 0))
def C (x y : Expr) := Expr.bind .lam ((Product x).fn y) (expand (x.wk 0) (.var 0))

theorem sub_flatten (s : Sub) (x m : Expr) :
    sub s (flatten x m) = flatten (sub s x) (sub s m) := by
  simp only [flatten,sampled,evaluate,sub,sub_Product,sub_wk]; rfl
theorem sub_expand (s : Sub) (x d : Expr) :
    sub s (expand x d) = expand (sub s x) (sub s d) := by
  simp only [expand,sub,sub_line,sub_wk]; rfl
theorem sub_U (s : Sub) (x y : Expr) : sub s (U x y) = U (sub s x) (sub s y) := by
  simp only [U,Expr.power,sub,sub_fn,sub_flatten,sub_wk]; rfl
theorem sub_C (s : Sub) (x y : Expr) : sub s (C x y) = C (sub s x) (sub s y) := by
  simp only [C,sub,sub_fn,sub_Product,sub_expand,sub_wk]; rfl

theorem flattenBeta (x m z : Expr) : Conv (.two .app (flatten x m) z) (sampled m z) := by
  refine .trans .beta ?_
  simp only [sampled,evaluate,Expr.subst,Expr.sub_wk]
  exact .refl _
theorem expandBeta (x d z : Expr) : Conv (.two .app (expand x d) z) (line x d z) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub_line,sub_replace,Expr.sub_wk,sub_replace,Expr.sub_wk]
  exact .refl _
theorem uBeta (x y m : Expr) : Conv (.two .app (U x y) m) (flatten x m) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub_flatten,sub_replace,Expr.sub_wk]
  exact .refl _
theorem cBeta (x y d : Expr) : Conv (.two .app (C x y) d) (expand x d) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub_expand,sub_replace,Expr.sub_wk]
  exact .refl _

theorem wkProduct (x : Expr) : (Product x).wk 0 = Product (x.wk 0) := by
  simp only [wk_subst,sub_Product]
theorem lineEta (x y m z : Expr) :
    Conv (line x (.two .app (U x y) m) z)
      (.bind .lam I (.two .app ((Expr.two .app m z).wk 0) (.var 0))) := by
  refine .bind (.refl _) ?_
  have h := convWk (uBeta x y m)
  rw [wk_subst (flatten x m),sub_flatten,← wk_subst,← wk_subst] at h
  have p : (direct x z).wk 0 = direct (x.wk 0) (z.wk 0) := by
    simp only [wk_subst,sub_direct]
  rw [p]
  exact .trans (.two h (directBeta _ _ _)) (.trans (flattenBeta _ _ _)
    (.two (.two (.refl _) .fst) .snd))
theorem roundPoint (x y d z : Expr) :
    Conv (.two .app (twice (U x y) (C x y) d) z)
      (.two .app d (repack (Product x) z)) :=
  .trans (.two (uBeta _ _ _) (.refl _)) (.trans (flattenBeta _ _ _)
    (.trans (.two (.trans (.two (cBeta _ _ _) (.refl _)) (expandBeta _ _ _)) (.refl _))
      (lineBeta _ _ _ _)))

variable {Γ : Env} {x y d m z : Expr}
variable (hx : Judges Γ x (.univ 1)) (hy : Judges Γ y (.univ 1))
include hx

theorem flattenTyped (hm : Judges Γ m (x.fn y.power)) :
    Judges Γ (flatten x m) ((Product x).fn y) := by
  have z := Judges.here (Γ:=Γ) (a:=Product x)
  rw [wkProduct] at z
  have h := hm.wkFn (Product x)
  rw [wk_power] at h
  exact .lam (productTyped hx) ((h.applyFn z.fst).applyFn z.snd)
theorem expandTyped (hd : Judges Γ d ((Product x).fn y)) :
    Judges Γ (expand x d) (x.fn y.power) := by
  have h := hd.wkFn x
  rw [wkProduct] at h
  rw [Expr.fn,wk_power]
  exact .lam hx ((Judges.basic .interval).after h (directTyped (hx.wk _) .here))

include hy
theorem uTyped : Judges Γ (U x y) ((x.fn y.power).fn ((Product x).fn y)) := by
  have m := Judges.here (Γ:=Γ) (a:=x.fn y.power)
  rw [wk_fn,wk_power] at m
  rw [Expr.fn,wk_fn,wkProduct]
  exact .lam (hx.fn hy.power) (flattenTyped (hx.wk _) m)
theorem cTyped : Judges Γ (C x y) (((Product x).fn y).fn (x.fn y.power)) := by
  have d := Judges.here (Γ:=Γ) (a:=(Product x).fn y)
  rw [wk_fn,wkProduct] at d
  rw [Expr.fn,wk_fn,wk_power]
  exact .lam ((productTyped hx).fn hy) (expandTyped (hx.wk _) d)
end RSTT.FlatParameters.Derivation.Edge38.Cylinder
