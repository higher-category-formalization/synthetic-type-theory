import TriangulatedModel.BinaryBinders

/-!
# Selecting the injection variables

Both arrows supplied to the restriction predicate are variables.
After substituting the canonical pair their values are the actual
injections, uniformly in the small motive.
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
variable {B : Cubes.{u+1}}

namespace Binary
open Section

namespace Rule
open Substitution
open VariableGlue (liftBase)
variable (X Y : Over B) (Q : Replacement (raw X Y))
  [Fibration X.hom] [Fibration Y.hom]


abbrev selected := liftBase (K := base X Y Q) (choice X Y Q)

def down : VariableGlue.forget (K := base X Y Q) (choice X Y Q) ⟶ Over.mk (𝟙 B) :=
  Over.homMk (args X Y Q).projection (by
    change (args X Y Q).projection ≫ 𝟙 B =
      (motives X Y Q).lift _ ≫ (motives X Y Q).projection ≫
        (R X Y Q).projection ≫ (L X Y Q).projection
    rw [Context.Family.lift_projection_assoc,enter_base])

theorem chosen_l :
    selected X Y Q ≫ leftVar X Y Q =
      quoted (inl X Y Q) (VariableGlue.forget (choice X Y Q)) := by
  rw [← quoted_change (inl X Y Q) (down X Y Q)]
  apply Over.OverMorphism.ext
  change (motives X Y Q).lift _ ≫ (motives X Y Q).projection ≫ (R X Y Q).projection ≫
    (L X Y Q).coord = (args X Y Q).projection ≫ (lTerm X Y Q).val
  rw [Context.Family.lift_projection_assoc,Context.Family.pair_projection_assoc,
    Context.Family.graph_coord]

theorem chosen_r :
    selected X Y Q ≫ rightVar X Y Q =
      quoted (inr X Y Q) (VariableGlue.forget (choice X Y Q)) := by
  rw [← quoted_change (inr X Y Q) (down X Y Q)]
  apply Over.OverMorphism.ext
  change (motives X Y Q).lift _ ≫ (motives X Y Q).projection ≫ (R X Y Q).coord =
    (args X Y Q).projection ≫ (rTerm X Y Q).val
  rw [Context.Family.lift_projection_assoc,Context.Family.pair_coord]

abbrev cone := varied X Y Q (leftVar X Y Q) (rightVar X Y Q)

abbrev motiveName := changeBase (motiveVar X Y Q) Q.q ≫ Motive.universal Q.q

abbrev motive : Over (cone X Y Q).q.left :=
  Over.mk (pullback.fst (motiveName X Y Q) Universe.generic)

theorem motive_code : HasCode (motive X Y Q).hom :=
  ⟨motiveName X Y Q,pullback.snd _ _,(IsPullback.of_hasPullback _ _).flip⟩

instance motive_fib : Fibration (motive X Y Q).hom := Maps.first_fib _

abbrev arrow := restriction (arg (base X Y Q) X) (arg (base X Y Q) Y)
  (cone X Y Q) (motive X Y Q)

abbrev evidence := Fibers.proof (arrow X Y Q)

theorem evidence_fib : Fibration (evidence X Y Q) := by
  have := arg_fib (base X Y Q) X
  have := arg_fib (base X Y Q) Y
  have := pair_fibration (arg (base X Y Q) X) (arg (base X Y Q) Y)
    (cone X Y Q) (motive X Y Q)
  have : Fibration (allSections (motive X Y Q)).hom :=
    Products.fibration (cone X Y Q).q.hom (motive X Y Q).hom
  exact Fibers.proof_fibration (arrow X Y Q)

theorem exists_witness :
    ∃ w, w ≫ evidence X Y Q = (choice X Y Q).hom :=
  Binary.isEquiv X Y Q (leftVar X Y Q) (rightVar X Y Q) (choice X Y Q)
    (chosen_l X Y Q) (chosen_r X Y Q) (motive X Y Q)

end Rule
end Binary
end HomotopyPushout
end RSTT.Triangulated
