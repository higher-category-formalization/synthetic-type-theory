import FlatParameters.Diagram38VerticalTests

/-! The vertical transport data of the gluing constructed from a diagram. -/
namespace RSTT.FlatParameters.Derivation.Diagram38
open TT
open RelativeGluing (Product Map Glue sub_Map sub_Product sub_Glue productTyped)
open GlueLift (Preserves)
open Glue36
open Glue36.Applied (args)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


theorem vertical {Γ : Env} {x q c : Expr}
    (hx : Judges Γ x (.univ 1)) (hq : Judges Γ q (target x))
    (hc : Judges Γ c (GluingHorn.LocalCut.localUnary 0)) :
    let r := Expr.one .fst q
    let f := source x r
    let g := dest x r
    let h := arrow x r
    let A := Reverse.glued x q
    ∃ a v w p, Judges Γ a (Display.sections x Realization.segalCode g) ∧
      Judges Γ v (Categories.pointRezk x g) ∧
      Judges Γ w (Categories.coherent (Product x) A) ∧
      Judges Γ p (Preserves (Product x) A (MarkedRows.pulled x g) (MarkedRows.project x f g h)) := by
  have r := recordOf hq
  have f := sourceTyped hx r
  have g := destTyped hx r
  have d := dataOf hq
  have k := Categories.tailTyped d
  obtain ⟨_,l⟩ := testsOfName hx f d.fst
  obtain ⟨_,t⟩ := testsOfName hx g k.fst
  have e := Categories.tailTyped t
  have inner := Triangle.promoteTyped hx g (Categories.tailTyped e).fst
  have seg := Realization.inferTyped hx g inner
  obtain ⟨⟨_,z⟩,⟨_,p⟩⟩ := MarkedRows.classified hc hx f g (arrowTyped hx r) l t (Categories.tailTyped k)
  exact ⟨_,_,_,_,seg,e.fst,Applied.choicesTyped z,p⟩
end RSTT.FlatParameters.Derivation.Diagram38
