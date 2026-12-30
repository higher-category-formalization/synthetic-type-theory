import TriangulatedModel.ConditionalRestriction
import TriangulatedModel.PushoutPackage

/-!
# The dependent sum over gluing paths

The first projection is the gluing path. Its second component
quantifies over all small motives. The restriction used by that
component depends on the path variable, including away from the
chosen path. We construct the section using only the fiber at
the original gluing path.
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
variable {B : Cubes.{u+1}} {A X Y Z : Over B}


namespace VariableGlue
open Substitution Transport

variable (f : A ⟶ X) (g : A ⟶ Y) (Q : Replacement (rawSum f g))

abbrev context := (product (Motive.names Q.q)).obj (paths f g Q)
abbrev pathVariable : context f g Q ⟶ paths f g Q := fst _ _
abbrev motiveVariable : context f g Q ⟶ Motive.names Q.q := snd _ _
abbrev motiveDisplay := first (paths f g Q) (Motive.names Q.q)
abbrev varied := cone f g Q (pathVariable f g Q)

abbrev motiveName :=
  changeBase (motiveVariable f g Q) Q.q ≫ Motive.universal Q.q
abbrev motive : Over (varied f g Q).q.left :=
  Over.mk (pullback.fst (motiveName f g Q) Universe.generic)

theorem motive_code : HasCode (motive f g Q).hom :=
  ⟨motiveName f g Q,pullback.snd _ _,(IsPullback.of_hasPullback _ _).flip⟩

instance motive_fib : Fibration (motive f g Q).hom := Maps.first_fib _

abbrev leftMap := arrow (context f g Q) f
abbrev rightMap := arrow (context f g Q) g
def transport := carry (varied f g Q).q.hom (motive f g Q).hom
def operation := action _ _ (transport f g Q)
abbrev restriction := Branches.restriction (leftMap f g Q) (rightMap f g Q)
  (varied f g Q) (motive f g Q) (transport f g Q) (operation f g Q)

abbrev evidence := Fibers.proof (restriction f g Q)
abbrev all := Products.display (motiveDisplay f g Q) (evidence f g Q)
abbrev sum := all f g Q ≫ (paths f g Q).hom

abbrev choice := chosen f g Q (Over.mk (𝟙 B))

theorem as_gluing : (choice f g Q).left = (Rule.gluingTerm f g Q).val := rfl

abbrev selected : Over (context f g Q).left :=
  Over.mk (pullback.snd (choice f g Q).left (motiveDisplay f g Q))

theorem selected_path :
    liftBase (K := context f g Q) (selected f g Q) ≫ pathVariable f g Q =
      chosen f g Q (forget (selected f g Q)) := by
  let T := selected f g Q
  let U := forget (K := context f g Q) T
  let a := pullback.fst (choice f g Q).left (motiveDisplay f g Q)
  have t : a ≫ (choice f g Q).left = T.hom ≫ (pathVariable f g Q).left := pullback.condition
  let u : U ⟶ Over.mk (𝟙 B) := Over.homMk a (by
    change a ≫ 𝟙 B = T.hom ≫ (context f g Q).hom
    rw [← Over.w (pathVariable f g Q),← Category.assoc,← t,Category.assoc,Over.w]
    rfl)
  have w : liftBase (K := context f g Q) T ≫ pathVariable f g Q =
      u ≫ choice f g Q := Over.OverMorphism.ext t.symm
  exact w.trans (chosen_change f g Q u)

variable [Fibration A.hom] [Fibration X.hom] [Fibration Y.hom]

attribute [local instance] Rule.input_fib

theorem selected_inhabited :
    ∃ h, h ≫ evidence f g Q = (selected f g Q).hom :=
  Branches.inhabit (leftMap f g Q) (rightMap f g Q) (varied f g Q)
    (motive f g Q) (transport f g Q) (operation f g Q) (selected f g Q)
    (below f g Q (pathVariable f g Q) (selected f g Q) (selected_path f g Q))

def term : Rule.Term (sum f g Q) := by
  let a := (selected_inhabited f g Q).choose
  have h := (selected_inhabited f g Q).choose_spec
  refine ⟨Products.abstraction (motiveDisplay f g Q) (evidence f g Q)
    (choice f g Q).left a h,?_⟩
  rw [sum,← Category.assoc]
  exact (congrArg (· ≫ (paths f g Q).hom)
    (Products.abstraction_over _ _ _ _ _)).trans (Over.w (choice f g Q))

theorem first_beta : (term f g Q).val ≫ all f g Q = (Rule.gluingTerm f g Q).val :=
  (Products.abstraction_over _ _ _ _ _).trans (as_gluing _ _ _)

theorem second_beta :
    Products.evaluate (motiveDisplay f g Q) (evidence f g Q) (choice f g Q).left
      (term f g Q).val (first_beta f g Q) = (selected_inhabited f g Q).choose :=
  Products.beta _ _ _ _ _

end VariableGlue
end HomotopyPushout
end RSTT.Triangulated
