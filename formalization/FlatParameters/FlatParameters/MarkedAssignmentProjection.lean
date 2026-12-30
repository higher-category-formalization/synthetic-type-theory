import FlatParameters.MarkedAssignment
import FlatParameters.MarkedLineProjection

/-! Supply the comparison of lifts when applying the preservation rule on a product line. -/
namespace RSTT.FlatParameters.Derivation.MarkedRows
open TT TT.Form TT.Induction Disjunction
open GlueLift (atLines decoratedOn projections ordinate bindTests markMap)
open RelativeGluing (atEach graph product family glued)
open GluingHorn (mapTo)
set_option maxRecDepth 32000
set_option maxHeartbeats 5900000

open Transpose (add)
open RelativeGluing (Map Product Glue Tests productTyped glueTyped)
open GlueLift (Selected Preserves)
open Promotion.DiagramTest (P pTyped)
variable {Γ : Env} {x f g h sf sg z l p u : Expr}
theorem assignProjection (hp : Judges Γ p (preservesRule 0))
    (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hs : Judges Γ sf (Categories.pointSimp x f)) (ht : Judges Γ sg (Categories.pointSimp x g))
    (hz : Judges Γ z (Selected x f g h))
    (hc : Judges Γ u (LocalSelection.compareLines (Product x) (Glue x f g h))) :
    SubOK Variables.projScope.env Γ (add (feeds LocalSelection.obligation p x f g h sf sg z) u) := by
  unfold Variables.projScope Variables.scope feeds
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    change Judges Γ u (sub (feeds LocalSelection.obligation p x f g h sf sg z) (Variables.conclusion 13))
    rw [conclusionSub _ (fun s => constSub s (LocalSelection.obligationTyped .empty)),comparisonEq]
    simp only [LocalSelection.compareLines,Display.sub_sections,sub_powMap,Expr.power,sub,
      RelativeGluing.sub_Product,RelativeGluing.sub_Glue,constSub _ (LocalSelection.obligationTyped .empty)]
    exact hc)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    change Judges Γ z (sub (setInputs LocalSelection.obligation p x f g h sf sg) inputSelection)
    rw [choice]
    exact hz)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact ht)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hs)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hh)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hg)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hf)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hx)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact hp)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact LocalSelection.obligationTyped Γ)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Categories.simplicialTyped Γ)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact pTyped Γ)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .lo)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .interval)
  intro i t ρ e
  cases e.1


end RSTT.FlatParameters.Derivation.MarkedRows
