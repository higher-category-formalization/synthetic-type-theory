import FlatParameters.Edge38Cylinder

/-! The uncurrying equivalence for arbitrary parameter types in U₁. -/
namespace RSTT.FlatParameters.Derivation.Edge38
open TT Diagram38
open RelativeGluing (Product productTyped sub_Product)
open Triangle (I)
set_option maxRecDepth 33000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 1300

namespace Cylinder
theorem wk_U (x y : Expr) : (U x y).wk 0 = U (x.wk 0) (y.wk 0) := by
  simp only [wk_subst,sub_U]
theorem wk_C (x y : Expr) : (C x y).wk 0 = C (x.wk 0) (y.wk 0) := by
  simp only [wk_subst,sub_C]
variable {Γ : Env} {x y d m z : Expr}
variable (hx : Judges Γ x (.univ 1)) (hy : Judges Γ y (.univ 1))
include hx hy

theorem leftAt (hm : Judges Γ m (x.fn y.power)) :
    ∃ p, Judges Γ p (roundTrip (C x y) (U x y) m) := by
  have k := (cTyped hx hy).applyFn ((uTyped hx hy).applyFn hm)
  have b := (hm.wkFn x).applyFn (Judges.here (Γ:=Γ) (a:=x))
  rw [wk_power] at b
  have t := Judges.ident (hy.power.wk x) ((k.wkFn x).applyFn .here)
    ((hm.wkFn x).applyFn .here)
  refine ⟨_,Ext.bodyTyped hx (hy.power.wk x) k hm
    (.lam hx ((Judges.piEta b).conv t (.two (.symm ?_) (.refl _))))⟩
  rw [twice,Expr.wk,Expr.wk,wk_C,wk_U]
  exact .trans (.two (cBeta _ _ _) (.refl _))
    (.trans (expandBeta _ _ _) (lineEta _ _ _ _))

theorem rightAt (hd : Judges Γ d ((Product x).fn y)) :
    ∃ p, Judges Γ p (roundTrip (U x y) (C x y) d) := by
  have k := (uTyped hx hy).applyFn ((cTyped hx hy).applyFn hd)
  have z := Judges.here (Γ:=Γ) (a:=Product x)
  have w := repackTyped ((productTyped hx).wk (Product x)) z
  have e := repackPathTyped (hx.wk (Product x)) (Judges.basic .interval) z
  refine ⟨_,Interval.pathTyped (productTyped hx) hy k hd w e ?_⟩
  rw [twice,Expr.wk,Expr.wk,wk_U,wk_C]
  exact roundPoint _ _ _ _

theorem inverse : ∃ p, Judges Γ p (invertible (x.fn y.power) ((Product x).fn y) (U x y)) := by
  have a := Judges.here (Γ:=Γ) (a:=x.fn y.power)
  have b := Judges.here (Γ:=Γ) (a:=(Product x).fn y)
  rw [wk_fn,wk_power] at a
  rw [wk_fn,wkProduct] at b
  obtain ⟨_,l⟩ := leftAt (hx.wk _) (hy.wk _) a
  obtain ⟨_,r⟩ := rightAt (hx.wk _) (hy.wk _) b
  rw [← wk_C,← wk_U] at l r
  exact ⟨_,QuasiInverse.isEquivTyped (hx.fn hy.power) ((productTyped hx).fn hy)
    (uTyped hx hy) (cTyped hx hy) (.lam (hx.fn hy.power) l)
    (.lam ((productTyped hx).fn hy) r)⟩
end Cylinder

def uncurry (x : Expr) := Cylinder.U x TT.cat
theorem sub_uncurry (s : Sub) (x : Expr) : sub s (uncurry x) = uncurry (sub s x) := by
  rw [uncurry,Cylinder.sub_U,constSub _ (Categories.categoryTyped .empty)]
  rfl

variable {Γ : Env} {x : Expr}
theorem uncurryTyped (hx : Judges Γ x (.univ 1)) :
    Judges Γ (uncurry x) ((x.fn TT.cat.power).fn (input x)) :=
  Cylinder.uTyped hx (Categories.categoryTyped Γ)
theorem invertibleUncurry (hx : Judges Γ x (.univ 1)) :
    ∃ p, Judges Γ p (invertible (x.fn TT.cat.power) (input x) (uncurry x)) :=
  Cylinder.inverse hx (Categories.categoryTyped Γ)

end RSTT.FlatParameters.Derivation.Edge38
