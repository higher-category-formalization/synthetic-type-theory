import TriangulatedModel.BinderMaps
import TriangulatedModel.BoundaryPairs

/-! # Substitution through the dependent sum of two sections with a common start -/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] kanQuillenModelCategory


namespace Boundary
open Binder
variable {X Y : Cubes.{u}} {B C : Family X} {B' C' : Family Y} {f : Y ⟶ X}

theorem again_pull (e : B' = B.pull f) :
    B'.again = B.again.pull (Binder.lift e) := by
  subst B'
  apply congrArg (Family.mk B.d)
  change (B.pull f).projection ≫ f ≫ B.name = B.lift f ≫ B.projection ≫ B.name
  rw [B.lift_projection_assoc]

abbrev twice (e : B' = B.pull f) := Binder.lift (again_pull e)

@[reassoc] theorem twice_left (e : B' = B.pull f) :
    twice e ≫ B.again.projection = B'.again.projection ≫ Binder.lift e :=
  (lifted (again_pull e)).base

@[reassoc] theorem twice_right (e : B' = B.pull f) :
    twice e ≫ B.lift B.projection = B'.lift B'.projection ≫ Binder.lift e := by
  subst B'
  apply B.square.hom_ext
  · have h : twice (show B.pull f = B.pull f from rfl) ≫ B.again.coord = (B.pull f).again.coord :=
      (eq_of_heq (Element.mk.inj (lifted (again_pull (show B.pull f = B.pull f from rfl))).term).2).symm
    change _ = ((B.pull f).lift _ ≫ B.lift f) ≫ _
    rw [Category.assoc,Category.assoc,B.lift_coord,B.lift_coord,Family.lift_coord]
    exact h
  · change _ = ((B.pull f).lift _ ≫ B.lift f) ≫ _
    rw [Category.assoc,Category.assoc,B.lift_projection,B.lift_projection,twice_left_assoc,
      Family.lift_projection_assoc]
    change (B.pull f).again.projection ≫ B.lift f ≫ B.projection = _
    rw [B.lift_projection]

theorem fiber_pull (e : B' = B.pull f) (u : C' = C.pull f) :
    fiber B' C' = (fiber B C).pull (twice e) := by
  subst C'
  apply congrArg (Family.mk C.d)
  change (B'.again.projection ≫ B'.projection) ≫ f ≫ C.name =
    twice e ≫ (B.again.projection ≫ B.projection) ≫ C.name
  rw [Category.assoc,Category.assoc _ B.projection,twice_left_assoc,
    ← Category.assoc _ B.projection,(lifted e).base,Category.assoc]

variable {m : (C.pull B.projection).Value} {m' : (C'.pull B'.projection).Value}
    (e : B' = B.pull f) (u : C' = C.pull f) (h : Over m m' (Binder.lift e))
include e u h

theorem condition_pull :
    condition B' C' m' = (condition B C m).pull (twice e) := by
  apply Binder.identity (fiber_pull e u)
  subst C'
  · have ht : m'.val = Binder.lift e ≫ m.val := eq_of_heq (Element.mk.inj h).2
    apply congrArg (Element.mk C.d)
    dsimp only [left]
    rw [ht,twice_left_assoc]
  · subst C'
    have ht : m'.val = Binder.lift e ≫ m.val := eq_of_heq (Element.mk.inj h).2
    apply congrArg (Element.mk C.d)
    dsimp only [right]
    rw [ht,twice_right_assoc]

theorem second_pull :
    B'.again.sigma (condition B' C' m') =
      (B.again.sigma (condition B C m)).pull (Binder.lift e) :=
  (lifted (again_pull e)).sigma (condition_pull e u h)

theorem pairs_pull : pairs B' C' m' = (pairs B C m).pull f :=
  (lifted e).sigma (second_pull e u h)

theorem encode_pull :
    (encode B' C' m').hom ≫ Binder.lift (pairs_pull e u h) =
      Binder.lift (condition_pull e u h) ≫ (encode B C m).hom := by
  change (B'.again.packMap _ ≫ B'.packMap _) ≫ _ =
    _ ≫ B.again.packMap _ ≫ B.packMap _
  rw [Category.assoc,(lifted e).packMap (lifted (second_pull e u h))
    (lifted (pairs_pull e u h)),← Category.assoc,
    (lifted (again_pull e)).packMap (lifted (condition_pull e u h))
      (lifted (second_pull e u h)),Category.assoc]

end Boundary
end RSTT.Triangulated.Context
