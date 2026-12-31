import FlatParameters.Triangle39Axis
import FlatParameters.IteratedGlue

/-! Both maps of the short-edge diagram preserve the chosen local edge predicate. The two middle families are identified by conversion. -/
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
open GlueLift (Preserves)
def a₀ (x a : Expr) := Applied.source (Applied.args x (lowRow x a) (.var 0))
def f (x a v : Expr) := Applied.alpha (Applied.args x (lowRow x a) v)
def atLast (x : Expr) := Expr.bind .lam x (point (x.wk 0) (.var 0) (coordinates hi hi))
def wSquare (x w : Expr) := Cocart.restrict 1 (square x) (retract x) w
theorem sub_a₀ (s : Sub) (x a : Expr) :
    sub s (a₀ x a) = a₀ (sub s x) (sub s a) := by
  simp only [a₀,src,sub,sub_Product,sub_lowRow,sub_wk]; rfl

variable (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a ((base x).fn (.univ 0)))
include hx ha

theorem wSquareTyped (hw : Judges Γ w (Categories.coherent (base x) a)) :
    Judges Γ (wSquare x w) (Categories.coherent (square x) (pull x a)) :=
  MarkedRows.reindexTest 1 (baseTyped hx) (squareTyped hx) (Categories.liftsTyped Γ)
    ha (retractTyped hx) (pullTyped hx ha) (.refl _) hw

theorem a₀Typed : Judges Γ (a₀ x a) (x.fn (.univ 0)) := by
  rw [a₀,src,wkLow]
  exact .lam hx ((lowRowTyped (hx.wk _) (wkFamily ha _)).applyFn
    (Cocart.putTyped (hx.wk _) (.basic .interval) .here (.basic .lo)))
theorem fTyped (hv : Judges Γ v (Categories.coherent (Product x) (lowRow x a))) :
    Judges Γ (f x a v) (Map x (a₀ x a) (mid x a)) :=
  Applied.alphaTyped (Applied.assigned hx (lowRowTyped hx ha) hv)

variable (hu : Judges Γ u (Categories.four (base x) a))
include hu

theorem a₀Four : ∃ k, Judges Γ k (Categories.four x (a₀ x a)) := by
  obtain ⟨_,e⟩ := lowFour hx ha hu
  exact Applied.axisFour (Applied.assigned hx (lowRowTyped hx ha) (Applied.choicesTyped e)) e false
theorem midFour : ∃ k, Judges Γ k (Categories.four x (mid x a)) := by
  obtain ⟨_,e⟩ := lowFour hx ha hu
  exact Applied.axisFour (Applied.assigned hx (lowRowTyped hx ha) (Applied.choicesTyped e)) e true
theorem a₂Four : ∃ k, Judges Γ k (Categories.four x (a₂ x a)) := by
  have e : Judges Γ (atLast x) (x.fn (base x)) := by
    rw [Expr.fn,wkBase]
    exact .lam hx (pointTyped (hx.wk _) .here (coordinatesTyped (.basic .hi) (.basic .hi)))
  exact MarkedRows.reindexFour (baseTyped hx) hx ha e (a₂Typed hx ha)
    (.bind (.refl _) (.two (.refl _) (Ext.familyBeta _ _).symm)) hu

theorem fPreserves (hv : Judges Γ v (Categories.coherent (Product x) (lowRow x a))) :
    ∃ p, Judges Γ p (Preserves x (a₀ x a) (mid x a) (f x a v)) := by
  obtain ⟨_,e⟩ := lowFour hx ha hu
  exact Applied.preservesTransport hx (lowRowTyped hx ha) e hv
theorem gPreserves (hv : Judges Γ v (Categories.coherent (Product x) (rightRow x a))) :
    ∃ p, Judges Γ p (Preserves x (mid x a) (a₂ x a) (g x a v)) := by
  obtain ⟨_,e⟩ := rightFour hx ha hu
  obtain ⟨_,r⟩ := Applied.preservesTransport hx (rightRowTyped hx ha) e hv
  have h := MarkedNames.preservesSort (by decide) hx (midTyped hx ha)
    (a₂Typed hx ha) (gTyped hx ha hv)
  exact ⟨_,r.conv h (IteratedGlue.preservesCongr x (startRight _ _ _) (endRight _ _ _)
    (.refl _))⟩

end RSTT.FlatParameters.Derivation.Triangle39
