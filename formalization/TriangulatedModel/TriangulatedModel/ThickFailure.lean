import TriangulatedModel.ThickReflection
import TriangulatedModel.Sets

/-!
# The extra square as an actual family of interval functions

The interval and its function object are injectively fibrant.
The nonzero family has zero values at both endpoints and violates
the upper estimate at the generic pair of coordinates.
-/
open CategoryTheory Opposite TinyInterval.Derived
open scoped Simplicial
namespace RSTT.IntervalSite
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open HomotopicalAlgebra HigherToposTheory MonoidalCategory CartesianMonoidalCategory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived
attribute [local instance] kanQuillenModelCategory

abbrev Names := Objectᵒᵖ ⥤ Type u
abbrev verticalSet : Names.{u} ⥤ Spaces.{u} :=
  (Functor.whiskeringRight _ _ _).obj (SimplicialObject.const (Type u))
abbrev components : Spaces.{u} ⥤ Names.{u} :=
  (Functor.whiskeringRight _ _ _).obj SSet.π₀Functor

def componentsVertical : components.{u} ⊣ verticalSet :=
  Adjunction.whiskerRight Objectᵒᵖ
    LeanFormalizations.Quasicategories.DiscreteTargetLabels.componentAdjunction

theorem vertical_fibration {A B : Names.{u}} (f : A ⟶ B) : Fibration (verticalSet.map f) := by
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro X Y i hi
  have h : WeakEquivalence i := (weakEquivalence_iff _).mpr hi.2
  have pointwise : ∀ P, IsIso ((components.map i).app P) :=
    fun P => simplicialGeometricWeakEquivalences_invertedBy_components (i.app P)
      ((weakEquivalence_iff _).mp ((weak_iff _).mp h P))
  have : IsIso (components.map i) := NatIso.isIso_of_isIso_app _
  exact (componentsVertical.hasLiftingProperty_iff i f).mp (HasLiftingProperty.of_left_iso _ _)

theorem vertical_fibrant (A : Names.{u}) : IsFibrant (verticalSet.obj A) := by
  let := componentsVertical.{u}.isRightAdjoint
  exact (isFibrant_iff_of_isTerminal (verticalSet.map (Limits.terminal.from A))
    (Limits.terminalIsTerminal.isTerminalObj verticalSet.{u} (Limits.terminal Names.{u}))).mpr (vertical_fibration _)

def names : Names.{u} where
  obj P := ULift.{u} (Value P.unop)
  map f := ↾fun x => ⟨reindex f.unop x.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem fibrant : IsFibrant interval.{u} := vertical_fibrant names

theorem function_fibrant : IsFibrant (shift.obj interval.{u}) :=
  vertical_fibrant (extend.op ⋙ names)

def family (a : Value Square) : interval.{u} ⟶ shift.obj interval where
  app P :=
    { app := fun _ => ↾fun x => ULift.up (reindex (extend.map x.down) a)
      naturality := by intros; rfl }
  naturality := by
    intro P Q i
    ext d x
    apply ULift.ext
    change (extend.map (i.unop ≫ x.down)) ≫ (show Square ⟶ I from a) =
      extend.map i.unop ≫ extend.map x.down ≫ _
    rw [extend.map_comp,Category.assoc]

theorem family_injective : Function.Injective family.{u} := by
  intro a b h
  let x : (interval.{u}.obj (op I)).obj (op ⦋0⦌) := ULift.up.{u} (𝟙 I)
  exact congrArg (fun f : interval.{u} ⟶ shift.obj interval =>
    ((f.app (op I)).app (op ⦋0⦌) x).down) h

def evalAt (i : Value I) : interval.{u} ⟶ interval where
  app P :=
    { app := fun _ => ↾fun x => ULift.up (reindex x.down i)
      naturality := by intros; rfl }
  naturality := by intros; rfl

def applyAt (f : interval.{u} ⟶ shift.obj interval) (i : Value I) : interval ⟶ interval :=
  lift (𝟙 _) (evalAt i) ≫ Power.uncurry f

theorem evaluate (a i) : applyAt.{u} (family a) i = evalAt (reindex (graph i) a) := rfl

theorem failure :
    family.{u} spike ≠ family ⊥ ∧
    applyAt (family.{u} spike) ⊥ = applyAt (family ⊥) ⊥ ∧
    applyAt (family.{u} spike) ⊤ = applyAt (family ⊥) ⊤ := by
  refine ⟨fun h => visible (family_injective h),?_,?_⟩
  · rw [evaluate,evaluate,show reindex (graph (⊥ : Value I)) spike = ⊥ from start_zero,map_bot]
  · rw [evaluate,evaluate,show reindex (graph (⊤ : Value I)) spike = ⊥ from finish_zero,map_bot]

end
end RSTT.IntervalSite
