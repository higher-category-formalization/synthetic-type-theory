import TriangulatedModel.Interval
import TriangulatedModel.Detection
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import LeanFormalizations.Quasicategories.DiscreteTargetLabels

/-!
# Sets as fibrant cubical spaces

Components are used to test maps into a set-valued presheaf. They are
not applied to the spaces testing equivalences in the modal axioms.
The diagonal of the interval is a fibration. Its strict equality display
therefore realizes the homotopy identity display.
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

abbrev Sets := Shapeᵒᵖ ⥤ Type u
abbrev vertical : Sets.{u} ⥤ Cubes.{u} :=
  (Functor.whiskeringRight _ _ _).obj (SimplicialObject.const (Type u))
abbrev components : Cubes.{u} ⥤ Sets.{u} :=
  (Functor.whiskeringRight _ _ _).obj SSet.π₀Functor

def componentsVertical : components.{u} ⊣ vertical :=
  Adjunction.whiskerRight Shapeᵒᵖ
    LeanFormalizations.Quasicategories.DiscreteTargetLabels.componentAdjunction

theorem components_invert {X Y : Cubes.{u}} (f : X ⟶ Y) (h : WeakEquivalence f) :
    IsIso (components.map f) := by
  have : ∀ P : Shapeᵒᵖ, IsIso ((components.map f).app P) :=
    fun P => simplicialGeometricWeakEquivalences_invertedBy_components (f.app P)
      ((weakEquivalence_iff _).mp ((weak_iff _).mp h P))
  exact NatIso.isIso_of_isIso_app _

theorem vertical_fibration {A B : Sets.{u}} (f : A ⟶ B) : Fibration (vertical.map f) := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro X Y i hi
  have := components_invert i ((weakEquivalence_iff _).mpr hi.2)
  exact (componentsVertical.hasLiftingProperty_iff i f).mp (HasLiftingProperty.of_left_iso _ _)

theorem vertical_fibrant (A : Sets.{u}) : IsFibrant (vertical.obj A) := by
  let := componentsVertical.{u}.isRightAdjoint
  exact (isFibrant_iff_of_isTerminal (vertical.map (terminal.from A))
    (terminalIsTerminal.isTerminalObj vertical.{u} (⊤_ Sets.{u}))).mpr (vertical_fibration _)

namespace Interval

def names : Sets.{u} where
  obj P := Value P.unop
  map g := ↾(reindex g.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem fibrant : IsFibrant interval.{u} := vertical_fibrant names

open MonoidalCategory CartesianMonoidalCategory

theorem diagonal : Fibration (lift (𝟙 interval.{u}) (𝟙 interval)) :=
  vertical_fibration (lift (𝟙 names) (𝟙 names))

end Interval
end RSTT.Triangulated
