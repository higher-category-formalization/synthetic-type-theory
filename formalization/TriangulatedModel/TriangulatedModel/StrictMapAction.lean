import TriangulatedModel.StrictMapEval

/-!
# Comparing the evaluated arrow with the cubical action

Use an arbitrary map of fibrant cubical types in the extended
locked context. The comparison at both endpoints is the same
one used for the derived counit.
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


namespace Context
open ModeAction
namespace StrictFlat

namespace World
open RSTT.ModalSTT
set_option maxRecDepth 4500
set_option maxHeartbeats 1100000

namespace Closed
variable {X Y : Cubes.{u}} [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y)

abbrev family (X Y : Cubes.{u}) [IsFibrant X] [IsFibrant Y] := (parameter Y).pull (parameter X).projection

def term : (family X Y).Value :=
  ⟨(parameter X).coord ≫ f,terminalIsTerminal.hom_ext _ _⟩

abbrev result := BoxMap.sectionOf empty (parameter X) (parameter Y) (term f)
abbrev mapped : (resolved X).obj ⟶ (resolved Y).obj :=
  BoxMap.map empty (parameter X) (parameter Y) (term f)

theorem name_pair :
    (empty.scope (parameter X)).name (BoxMap.pair empty (parameter X) ≫ (term f).val) =
      (iso X).hom ≫ discrete.map f := by
  let D := empty.scope (parameter X)
  let T := parameter X
  have e : BoxMap.pair empty (parameter X) ≫ (term f).val =
      (empty.fresh T).val ≫ f := Family.pair_coord_assoc _ _ _ _
  rw [e]
  change (adj .flat).homEquiv _ _ (D.compare.hom ≫ _ ≫ f) = _
  rw [← Category.assoc,Adjunction.homEquiv_naturality_right]
  exact congrArg (· ≫ discrete.map f) (empty.name_fresh T)

theorem into_coord :
    (resolved X).into ≫ (box X).coord = (empty.choice (parameter X)).i.left := by
  have e : enter X ≫ (box X).coord = (iso X).hom ≫ (empty.choice (parameter X)).i.left :=
    Locked.promote_snd .flat (A X) _
  change ((iso X).inv ≫ enter X) ≫ _ = _
  rw [Category.assoc,e,Iso.inv_hom_id_assoc]

theorem comparison :
    (resolved X).into ≫ mapped f = discrete.map f ≫ (resolved Y).into := by
  apply (box Y).square.hom_ext
  · have e : enter X ≫ mapped f ≫ (box Y).coord =
        (empty.scope (parameter X)).name (BoxMap.pair empty (parameter X) ≫ (term f).val) ≫
          (empty.choice (parameter Y)).i.left :=
      BoxMap.beta empty (parameter X) (parameter Y) (term f)
    change (((iso X).inv ≫ enter X) ≫ mapped f) ≫ (box Y).coord = _
    rw [Category.assoc,Category.assoc,e,name_pair,Category.assoc (iso X).hom,
      Iso.inv_hom_id_assoc,Category.assoc,into_coord]
  · exact terminalIsTerminal.hom_ext _ _

theorem detected : Flat.Invertible (mapped f) ↔ WeakEquivalence (point.map f) :=
  Flat.invariant (resolved X) (resolved Y) (comparison f)

end Closed

end World
end StrictFlat
end Context
end RSTT.Triangulated
