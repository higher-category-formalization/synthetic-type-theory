import FlatParameters.NamedLeft
import FlatParameters.AtProjection

namespace RSTT.FlatParameters.Derivation.NamedArrows
open TT
set_option maxRecDepth 35000
set_option maxHeartbeats 5900000
set_option pp.maxSteps 1000

open Diagram38.Interval (X xTyped)
open Diagram38.Fibers (ends endsTyped pair pairTyped q qTyped qBeta atTarget targetEnds)
open RelativeGluing (Map sub_Map)
open Diagram38 (RTyped R source dest arrow)
variable {Γ : Env} {u v z w h r e a b : Expr}

open Diagram38.Fibers (arrows arrowsTyped ordinary)
def projection := Display.fst (ends X) rel
theorem projectionTyped (Γ : Env) : Judges Γ projection (V.fn (ends X)) :=
  Display.fstTyped (endsTyped (xTyped Γ)) (relTyped Γ)
theorem commutesAt {f : Expr} (hf : Judges Γ f (V.fn W)) (k : Reads f) (hw : Judges Γ w V) :
    ∃ p, Judges Γ p (.two .ident (twice (q X) f w) (.two .app projection w)) := by
  have y := yTyped Γ
  have d := qTyped (xTyped Γ)
  have s := k w
  have t := repackPathTyped y (y.wk Y) hw.fst
  have m : Conv (twice (q X) f w) (expanded (.one .fst w)) :=
    .trans (qBeta X _) (.pack (.refl _) s.left s.right)
  exact ⟨_,t.conv (.ident (endsTyped (xTyped Γ)) (d.applyFn (hf.applyFn hw))
    ((projectionTyped Γ).applyFn hw)) (.two m.symm (.symm .beta))⟩

theorem overEnds (Γ : Env) : ∃ f t e, Judges Γ f (V.fn W) ∧
    Judges Γ t (invertible V W f) ∧ Judges Γ e (Specified.commutes V projection (q X) f) := by
  obtain ⟨f,h,k⟩ := build Γ
  obtain ⟨_,t⟩ := bijective h k
  have a := Judges.here (Γ:=Γ) (a:=V)
  have b := h.wkFn V
  have c := Expr.closed_wk _ 0 (vTyped .empty).scope
  rw [c] at a
  rw [c,Expr.closed_wk _ 0 (wTyped .empty).scope] at b
  obtain ⟨e,m⟩ := commutesAt b k a
  refine ⟨_,_,.bind .lam V e,h,t,?_⟩
  rw [Specified.commutes,Display.eval,Expr.closed_wk _ 0 (qTyped (xTyped .empty)).scope,
    Expr.closed_wk _ 0 (projectionTyped .empty).scope]
  exact .lam (vTyped Γ) m

theorem compare (hu : Judges Γ u Y) (hv : Judges Γ v Y) :
    ∃ p, Judges Γ p (equivType (arrows X u v) (M u v)) := by
  have x := xTyped Γ
  have a := endsTyped x
  have b := pairTyped x hu hv
  have r := relTyped Γ
  have g := Display.pointComparisonTyped a r b
  have t := Display.overTyped a r b
  have m : Conv (.two .app rel (pair X u v)) (M u v) :=
    (relBeta _).trans (mCongr .fst .snd)
  have e := g.conv (equivTyped (mTyped hu hv) t) (equivCongr m (.refl _))
  obtain ⟨f,_,_,h,i,k⟩ := overEnds Γ
  have j := Diagram38.Fibers.ordinary (vTyped Γ) (wTyped Γ) a (projectionTyped Γ) (qTyped x) h i k b
  have z := arrowsTyped x hu hv
  exact ⟨_,Equiv.symmTyped (mTyped hu hv) z (Equiv.composeTyped (mTyped hu hv) t z e j)⟩

end RSTT.FlatParameters.Derivation.NamedArrows
