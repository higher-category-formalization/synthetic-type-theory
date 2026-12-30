import TriangulatedModel.TriangleChange
import TriangulatedModel.BoundarySubstitution
import TriangulatedModel.ToBoundary

/-! # Substitution commutes strictly with boundary restriction -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace A2.Restriction
open Binder
variable {X Y : Cubes.{u}} (A : Family (first X)) (f : Y ⟶ X)

theorem evaluate_pull : Over (evaluate A) (evaluate (reindex A f))
    (Binder.lift (section_pull A f)) :=
  (step_along f).evaluate (show reindex A f = A.pull (step f) from rfl)
    (show Over (value (lo X)) (value (lo Y)) f from rfl)

theorem boundary_pull : boundary (reindex A f) = (boundary A).pull f :=
  Boundary.pairs_pull (section_pull A f) (bottom_pull A f) (evaluate_pull A f)

variable (t : (triangleType A).Value)

theorem witness_pull : Over (witness A t) (witness (reindex A f) (change A f t)) f :=
  congrArg (Element.mk (Display.identity A.d)) (path_change A f t)

theorem toBoundary_subst :
    (toBoundary (reindex A f) (change A f t)).val = f ≫ (toBoundary A t).val := by
  have h := Boundary.pack_pull (section_pull A f)
    (sideSection_change A f t) (diagSection_change A f t)
    (bottom_pull A f) (evaluate_pull A f) (witness_pull A f t)
  exact eq_of_heq (Element.mk.inj h).2

theorem natural {A' : Family (first Y)} (e : A' = reindex A f)
    {t' : (triangleType A').Value} (r : Over t t' f) :
    Over (toBoundary A t) (toBoundary A' t') f := by
  subst A'
  have ht : t' = change A f t := Subtype.ext (eq_of_heq (Element.mk.inj r).2)
  subst t'
  exact congrArg (Element.mk (boundary A).d) (toBoundary_subst A f t)

end A2.Restriction
end RSTT.Triangulated.Context
