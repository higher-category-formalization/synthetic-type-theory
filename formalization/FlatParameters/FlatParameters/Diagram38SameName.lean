import FlatParameters.Diagram38SameExt

/-! Comparison with any specified classifier name over the cylinder. -/
namespace RSTT.FlatParameters.Derivation.Diagram38
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
open GlueLift (Preserves)
open Glue36
open Glue36.Applied (args)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

theorem fromName {Γ : Env} {x a w r q e : Expr}
    (hx : Judges Γ x (.univ 1))
    (ha : Judges Γ a ((Product x).fn (.univ 0)))
    (hw : Judges Γ w (Categories.coherent (Product x) a))
    (hr : Judges Γ r (Categories.names (Product x) a))
    (hq : Judges Γ q (target x))
    (he : Judges Γ e (.two .ident (decode x a w) (.one .fst q))) :
    ∃ p, Judges Γ p (.two .ident (.two .app (map x) (.one .fst r)) q) := by
  have d : Judges Γ (.one .fst r) (input x) := hr.fst
  obtain ⟨_,k⟩ := sameDecodeOfFour hx (decodedTyped hx d) ha (testsTyped hx d)
    (witnessTyped hx d) hw (pathOfFiber hr)
  have y := hx.fn (arrowTypeTyped Γ)
  have t := y.concat (outputTyped hx d) (decodeTyped hx ha hw) (recordOf hq) k he
  have m := (mapTyped hx).applyFn d
  have v := t.conv (.ident y (recordOf m) (recordOf hq)) (.two (action x _).symm (.refl _))
  exact targetExt hx m hq v
end RSTT.FlatParameters.Derivation.Diagram38
