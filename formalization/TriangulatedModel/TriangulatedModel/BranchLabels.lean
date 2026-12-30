import TriangulatedModel.SpanBranches
import TriangulatedModel.LabeledFamily

/-!
# Computing the labels after substitution

Changing the chosen branches restricts their two evaluations.
The path coordinate only depends on the common argument.
-/
open CategoryTheory Opposite Limits
open TinyInterval.Derived
open scoped Simplicial

noncomputable section
namespace RSTT.Triangulated

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory


namespace HomotopyPushout
open Universe Universe.Split
variable {B : Cubes.{u}} {A X Y Z : Over B}


namespace Branches
open Section Transport MonoidalClosed
variable (f : A ⟶ X) (g : A ⟶ Y) (Q : CylinderCone (rawSum f g))
  (M : Over Q.q.left)

open MonoidalCategory
variable {K : Over B} (h : K ⟶ pair f g Q M)

theorem label_start :
    (changeBase h A ≫ label f g Q M) ≫ initialValue Q.q.hom M.hom =
      sub K f ≫ Section.read _ _ (h ≫ l f g Q M) := by
  have e : changeBase h A ≫ sub (pair f g Q M) f =
      sub K f ≫ changeBase h X := (HomotopyPushout.natural f h).symm
  rw [Category.assoc,label,pose_start,a0,← Category.assoc,e,
    Category.assoc,Section.read_natural]

theorem label_end :
    (changeBase h A ≫ label f g Q M) ≫ endpoint Q.q.hom M.hom =
      sub K g ≫ Section.read _ _ (h ≫ r f g Q M) := by
  have e : changeBase h A ≫ sub (pair f g Q M) g =
      sub K g ≫ changeBase h Y := (HomotopyPushout.natural g h).symm
  rw [Category.assoc,label,pose_end,a1,← Category.assoc,e,
    Category.assoc,Section.read_natural]

theorem label_curve :
    (changeBase h A ≫ label f g Q M) ≫ route Q.q.hom M.hom =
      curry (weight ◁ second K A ≫ pathMap f g Q) := by
  rw [Category.assoc,label,pose_route,pathArg,Category.assoc,glue_curve,
    ← Category.assoc,change_second,curry_natural_left]

abbrev lifts := Family.bundle (label f g Q M) (Lift Q.q.hom M.hom)
abbrev after (c : Carry Q.q.hom M.hom) :=
  Family.bundle (label f g Q M) (EqAfter Q.q.hom M.hom c)
abbrev sides := Family.base (label f g Q M) (Lift Q.q.hom M.hom)
abbrev morph (m : K ⟶ lifts f g Q M) :=
  Family.read (label f g Q M) (Lift Q.q.hom M.hom) m

abbrev pathVal (m : K ⟶ lifts f g Q M) :=
  morph f g Q M m ≫ Route.path Q.q.hom M.hom (along Q.q.hom M.hom)

variable (m : K ⟶ lifts f g Q M)

theorem path_data' :
    pathVal f g Q M m ≫ (Identity.boundary M.hom).π =
      (changeBase (m ≫ sides f g Q M) A ≫ label f g Q M) ≫
        Route.problemAt Q.q.hom M.hom (along Q.q.hom M.hom) := by
  have e : Route.path Q.q.hom M.hom (along Q.q.hom M.hom) ≫ (Identity.boundary M.hom).π =
      (Lift Q.q.hom M.hom).hom ≫ Route.problemAt Q.q.hom M.hom (along Q.q.hom M.hom) :=
    pullback.condition
  rw [pathVal,Category.assoc,e,← Category.assoc,morph,Family.read_over]

theorem attach :
    endPoint false _ ≫ uncurry (pathVal f g Q M m) =
        sub K f ≫ Section.read _ _ ((m ≫ sides f g Q M) ≫ l f g Q M) ∧
      endPoint true _ ≫ uncurry (pathVal f g Q M m) =
        sub K g ≫ Section.read _ _ ((m ≫ sides f g Q M) ≫ r f g Q M) ∧
      uncurry (pathVal f g Q M m) ≫ M.hom = weight ◁ second K A ≫ pathMap f g Q := by
  have w := (track_iff Q.q.hom M.hom (changeBase (m ≫ sides f g Q M) A ≫ label f g Q M)
    (uncurry (pathVal f g Q M m))).mp (by rw [curry_uncurry];exact path_data' _ _ _ _ _)
  rw [label_start,label_end,label_curve] at w
  exact ⟨w.1,w.2.1,curry_injective w.2.2⟩

def unpack : Datum f g Q M K where
  l := (m ≫ sides f g Q M) ≫ l f g Q M
  r := (m ≫ sides f g Q M) ≫ r f g Q M
  track := uncurry (pathVal f g Q M m)
  over := (attach f g Q M m).2.2
  source := (attach f g Q M m).1
  target := (attach f g Q M m).2.1

end Branches
end HomotopyPushout
end RSTT.Triangulated
