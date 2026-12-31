import FlatParameters.Triangle39Arrow
import FlatParameters.Triangle39Total

/-! Compare the restrictions used in the cylinder construction with the first side and last vertex of the triangle. -/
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
open MarkedRows (pulled pulledTyped fstPoint)

def side (x e : Expr) := Expr.bind .lam (Product x)
  (point (x.wk 0) (.one .fst (.var 0)) (.two .app (e.wk 0) (.one .snd (.var 0))))
def face (x a e : Expr) := after (Product x) a (side x e)
theorem sub_side (s : Sub) (x e : Expr) :
    sub s (side x e) = side (sub s x) (sub s e) := by
  simp only [side,sub,sub_Product,sub_point,sub_wk]; rfl
theorem sub_face (s : Sub) (x a e : Expr) :
    sub s (face x a e) = face (sub s x) (sub s a) (sub s e) := by
  rw [face,sub_after,sub_Product,sub_side]; rfl
theorem sideBeta (x e z : Expr) :
    Conv (.two .app (side x e) z)
      (point x (.one .fst z) (.two .app e (.one .snd z))) := by
  refine .trans .beta ?_
  rw [← sub_replace,sub_point,sub_replace,Expr.sub_wk,sub_replace,sub_replace]
  simp only [Expr.subst,Expr.sub_wk]
  exact .refl _
theorem faceBeta (x a e z : Expr) : Conv (.two .app (face x a e) z)
    (.two .app a (point x (.one .fst z) (.two .app e (.one .snd z)))) :=
  .trans (afterBeta _ _ _ _) (.two (.refl _) (sideBeta _ _ _))
theorem wkFace (x a e : Expr) :
    (face x a e).wk 0 = face (x.wk 0) (a.wk 0) (e.wk 0) := by
  simp only [wk_subst,sub_face]
theorem sideTyped {e : Expr} (hx : Judges Γ x (.univ 1)) (he : Judges Γ e (I.fn shape)) :
    Judges Γ (side x e) ((Product x).fn (base x)) := by
  have z := fstPoint Γ x
  rw [Expr.fn,wkBase]
  exact .lam (productTyped hx)
    (pointTyped (hx.wk _) z.fst ((he.wkFn _).applyFn z.snd))

variable (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a ((base x).fn (.univ 0)))
include hx ha

theorem faceTyped {e : Expr} (he : Judges Γ e (I.fn shape)) :
    Judges Γ (face x a e) ((Product x).fn (.univ 0)) :=
  (productTyped hx).after ha (sideTyped hx he)

theorem lowAt (hz : Judges Γ z (Product x)) :
    ∃ k, Judges Γ k (.two .ident (.two .app (lowRow x a) z) (.two .app (face x a edge01) z)) := by
  have t : Judges Γ (.one .snd z) I := hz.snd
  have e := (edge01Typed Γ).applyFn t
  obtain ⟨_,p⟩ := coordinatePath t (.basic .lo) e (.trans (.one .beta) .fst)
    (.trans (.one (.one .beta)) (.trans (.one .snd) .fst))
  have k := (branchTyped hx ha hz.fst).ap (coordinatesTyped t (.basic .lo)) e p
  exact ⟨_,k.conv (.ident (.typeU 0) ((lowRowTyped hx ha).applyFn hz)
    ((faceTyped hx ha (edge01Typed Γ)).applyFn hz))
    (.two (.trans (branchBeta _ _ _ _) (lowRowBeta _ _ _).symm)
      (.trans (branchBeta _ _ _ _) (faceBeta _ _ _ _).symm))⟩
theorem highAt (hz : Judges Γ z (Product x)) :
    ∃ k, Judges Γ k (.two .ident (.two .app (highRow x a) z) (.two .app (pulled x (a₂ x a)) z)) := by
  have t : Judges Γ (.one .snd z) I := hz.snd
  have k := (branchTyped hx ha hz.fst).ap (coordinatesTyped t (.basic .hi))
    (coordinatesTyped (.basic .hi) (.basic .hi)) (topWitnessTyped t)
  exact ⟨_,k.conv (.ident (.typeU 0) ((highRowTyped hx ha).applyFn hz)
    ((pulledTyped hx (a₂Typed hx ha)).applyFn hz))
    (.two (shiftDomain _ _ _).symm (shiftTarget _ _ _).symm)⟩

theorem atZero : ∃ p, Judges Γ p (.two .ident (lowRow x a) (face x a edge01)) := by
  obtain ⟨v,k⟩ := lowAt (hx.wk _) (wkFamily ha _) (fstPoint Γ x)
  refine ⟨_,Ext.bodyTyped (productTyped hx) (.typeU 0) (lowRowTyped hx ha)
    (faceTyped hx ha (edge01Typed Γ)) (.lam (productTyped hx) (t:=v) ?_)⟩
  rw [wkFace,wkLow]
  exact k
theorem atOne : ∃ p, Judges Γ p (.two .ident (highRow x a) (pulled x (a₂ x a))) := by
  obtain ⟨v,k⟩ := highAt (hx.wk _) (wkFamily ha _) (fstPoint Γ x)
  refine ⟨_,Ext.bodyTyped (productTyped hx) (.typeU 0) (highRowTyped hx ha)
    (pulledTyped hx (a₂Typed hx ha)) (.lam (productTyped hx) (t:=v) ?_)⟩
  rw [wkLast,wkHigh]
  exact k

end RSTT.FlatParameters.Derivation.Triangle39
