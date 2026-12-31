import FlatParameters.Triangle39Transport

/-! The comparison at height one is an equivalence on total spaces. Its proof uses the contraction of the fiber of a total projection at each target pair. -/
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
open MarkedRows (pulled pulledTyped)
open TotalContraction (onTotal eachAt)

theorem invertibleCongr {a b f c d g : Expr} (ha : Conv a c) (hb : Conv b d) (hf : Conv f g) :
    Conv (invertible a b f) (invertible c d g) := by
  have e := convSub (s:=MarkedRows.fourArgs a b f f) (t:=MarkedRows.fourArgs c d g g)
    (by intro n; match n with
        | 0 | 1 => exact hf
        | 2 => exact hb
        | 3 => exact ha
        | _+4 => exact .refl _) (invertible (.var 3) (.var 2) (.var 1))
  rw [sub_invertible,sub_invertible] at e
  exact e

theorem alongEq (x a u i : Expr) :
    Transport.along shape (branch x a u) (coordinates i hi) (coordinates hi hi) (topWitness i)
      = shiftAt x a u i := by
  rw [Transport.along,wkBranch,wkCoordinates,wkCoordinates,wk_subst (topWitness i),
    sub_topWitness,← wk_subst]
  rfl

variable (hx : Judges Γ x (.univ 1)) (ha : Judges Γ a ((base x).fn (.univ 0)))
include hx ha

theorem pointEquiv (hz : Judges Γ z (Product x)) :
    ∃ e, Judges Γ e (eachAt (highRow x a) (pulled x (a₂ x a)) (shift x a) z) := by
  obtain ⟨_,k⟩ := Transport.apply (shapeTyped Γ) (branchTyped hx ha hz.fst)
    (coordinatesTyped hz.snd (.basic .hi)) (coordinatesTyped (.basic .hi) (.basic .hi))
    (topWitnessTyped hz.snd)
  rw [Transport.goal,← show hi = Expr.basic .hi from rfl,alongEq] at k
  have f := RelativeGluing.mapping (shiftTyped hx ha) hz
  exact ⟨_,k.conv (invertibleTyped ((highRowTyped hx ha).applyFn hz)
    ((pulledTyped hx (a₂Typed hx ha)).applyFn hz) f)
    (invertibleCongr (shiftDomain _ _ _).symm (shiftTarget _ _ _).symm
      (shiftPoint _ _ _).symm)⟩

theorem shiftTotal :
    ∃ e, Judges Γ e (onTotal (Product x) (highRow x a) (pulled x (a₂ x a)) (shift x a)) := by
  have k := productTyped hx
  have d := highRowTyped hx ha
  have r := pulledTyped hx (a₂Typed hx ha)
  have f := shiftTyped hx ha
  let w := Display.total (Product x) (pulled x (a₂ x a))
  have z := Judges.here (Γ:=Γ) (a:=w)
  rw [show w = Display.total (Product x) (pulled x (a₂ x a)) from rfl,Display.wk_total] at z
  have t := z.fst
  rw [wkProd] at t
  obtain ⟨u,p⟩ := pointEquiv (hx.wk _) (wkFamily ha _) t
  have m := TotalContraction.wkMap f w
  have y : Judges (Γ.bind w) u
      (eachAt ((highRow x a).wk 0) ((pulled x (a₂ x a)).wk 0) ((shift x a).wk 0)
        (.one .fst (.var 0))) := by
    simpa only [wk_subst,sub_shift,sub_highRow,MarkedRows.sub_pulled,sub_a₂,Env.bind,w] using p
  obtain ⟨e,v⟩ := TotalContraction.transfer (by decide) (k.wk w) (d.wkFn w) (r.wkFn w) m z y
  refine ⟨_,Judges.lam (t:=e) (Display.totalTyped k r) ?_⟩
  simpa only [wk_subst,Display.sub_total,TotalContraction.sub_projection,Env.bind] using v

end RSTT.FlatParameters.Derivation.Triangle39
