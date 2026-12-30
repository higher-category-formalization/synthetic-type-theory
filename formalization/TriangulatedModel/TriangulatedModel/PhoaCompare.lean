import TriangulatedModel.PhoaDetection
import TriangulatedModel.BinderMaps

/-! # Reindexing the hypotheses and conclusion of endpoint detection -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory

namespace A2.Phoa
open Binder

variable {X Y Z : Cubes.{u}}

theorem change_twice (f : (fn X).Value) (p : Y ⟶ X) (q : Z ⟶ Y) :
    change (change f p) q = change f (q ≫ p) := Subtype.ext (Category.assoc _ _ _).symm

theorem change_square {W : Cubes.{u}} (f : (fn X).Value) {p : Y ⟶ X} {q : Z ⟶ X}
    {v : W ⟶ Y} {w : W ⟶ Z} (h : v ≫ p = w ≫ q) :
    change (change f p) v = change (change f q) w := by
  rw [change_twice,change_twice,h]

variable (f g : (fn X).Value) (p : Y ⟶ X)

theorem starts_pull :
    starts (change f p) (change g p) = (starts f g).pull p :=
  pointwise_pull f g (lo X) p

abbrev startLift := Binder.lift (starts_pull f g p)

theorem endType :
    ends f g = pointwise (change f (starts f g).projection) (change g (starts f g).projection)
      (hi _) := (pointwise_pull f g (hi X) (starts f g).projection).symm

theorem ends_pull :
    ends (change f p) (change g p) = (ends f g).pull (startLift f g p) := by
  have h := (lifted (starts_pull f g p)).base
  rw [endType,endType,change_square f h.symm,change_square g h.symm]
  exact pointwise_pull _ _ (hi _) (startLift f g p)

abbrev endLift := Binder.lift (ends_pull f g p)

theorem forget_pull : endLift f g p ≫ forget f g = forget (change f p) (change g p) ≫ p := by
  have h := (lifted (starts_pull f g p)).base
  have k := (lifted (ends_pull f g p)).base
  rw [forget,forget,endLift,← Category.assoc,k,Category.assoc,startLift,h,Category.assoc]

theorem same_pull : same (change f p) (change g p) = (same f g).pull (endLift f g p) := by
  rw [same,same,change_square f (forget_pull f g p).symm,change_square g (forget_pull f g p).symm]
  exact Binder.identity (fn_pull (endLift f g p)) rfl rfl

theorem detect_pull : detect (change f p) (change g p) = (detect f g).pull p :=
  (lifted (starts_pull f g p)).pi
    ((lifted (ends_pull f g p)).pi (same_pull f g p))

theorem first_pull : firstVar Y = change (firstVar X) (fnLift (fnLift p)) := by
  rw [firstVar,firstVar,variable_pull p]
  exact change_square _ (lifted (fn_pull (fnLift p))).base.symm

theorem next_pull : nextVar Y = change (nextVar X) (fnLift (fnLift p)) :=
  variable_pull (fnLift p)

theorem comparison_pull : detect (firstVar Y) (nextVar Y) =
    (detect (firstVar X) (nextVar X)).pull (fnLift (fnLift p)) := by
  rw [first_pull p,next_pull p,detect_pull]

theorem detectType_pull : detectType Y = (detectType X).pull p :=
  (lifted (fn_pull p)).pi ((lifted (fn_pull (fnLift p))).pi (comparison_pull p))

theorem orderedBody_pull : orderedBody Y = (orderedBody X).pull (fnLift p) := by
  rw [orderedBody,orderedBody,variable_pull p]
  change Le (atArg _ (fnLift p ≫ lo _)) (atArg _ (fnLift p ≫ hi _)) = _
  rw [app_pull,app_pull,le_pull]

theorem orderedType_pull : orderedType Y = (orderedType X).pull p :=
  (lifted (fn_pull p)).pi (orderedBody_pull p)

theorem principleType_pull : principleType Y = (principleType X).pull p :=
  const_pull (orderedType_pull p) (detectType_pull p)

end A2.Phoa
end RSTT.Triangulated.Context
