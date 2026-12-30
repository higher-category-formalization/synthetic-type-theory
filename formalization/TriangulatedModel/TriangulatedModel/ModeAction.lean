import TriangulatedModel.ModalCode
import LICSModes.Mode

/-!
# LICS modes on triangulated diagrams

In a context, successive locks act by the left adjoints in the order
of declaration. A mode inequality acts in reverse by a key.
-/
open CategoryTheory Limits TinyInterval.Derived HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen TinyInterval.Derived Simplicial
open RSTT.LICS RSTT.LICS.Mode
noncomputable section
namespace RSTT.Triangulated.Context
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] kanQuillenModelCategory

namespace ModeAction

def read : Mode → Cubes.{u} ⥤ Cubes.{u} := fun μ => match μ with
  | Mode.plain => 𝟭 _
  | Mode.op => opposite
  | Mode.flat => discrete
  | Mode.sharp => RSTT.Triangulated.sharp

def lock : Mode → Cubes.{u} ⥤ Cubes.{u} := fun μ => match μ with
  | Mode.plain => 𝟭 _
  | Mode.op => opposite
  | Mode.flat => shapeLock
  | Mode.sharp => discrete

def adj : (μ : Mode) → lock.{u} μ ⊣ read μ := fun μ => match μ with
  | Mode.plain => Adjunction.id
  | Mode.op => oppositeSelf
  | Mode.flat => shapeDiscrete
  | Mode.sharp => discreteSharp

instance (μ : Mode) : (read.{u} μ).IsRightAdjoint := (adj μ).isRightAdjoint

theorem stable : (μ : Mode) → Modal.Stable (read.{u} μ) := fun μ => match μ with
  | Mode.plain => Modal.plain
  | Mode.op => Modal.opStable
  | Mode.flat => Modal.flat
  | Mode.sharp => Modal.sharpStable

theorem bounded : (μ : Mode) → Modal.Bounded (read.{u+1} μ) := fun μ => match μ with
  | Mode.plain => Modal.plain_bounded
  | Mode.op => Modal.op_bounded
  | Mode.flat => Modal.flat_bounded
  | Mode.sharp => Modal.sharp_bounded

def compose : ∀ ν μ : Mode, read.{u} μ ⋙ read ν ≅ read (ν ⋆ μ) := fun ν μ => match ν, μ with
  | Mode.plain, μ => (read μ).rightUnitor
  | Mode.flat, Mode.plain => discrete.leftUnitor
  | Mode.flat, Mode.flat => flatFlat
  | Mode.flat, Mode.sharp => flatSharp
  | Mode.flat, Mode.op => flatOp
  | Mode.sharp, Mode.plain => RSTT.Triangulated.sharp.leftUnitor
  | Mode.sharp, Mode.flat => sharpFlat
  | Mode.sharp, Mode.sharp => sharpSharp
  | Mode.sharp, Mode.op => sharpOp
  | Mode.op, Mode.plain => opposite.leftUnitor
  | Mode.op, Mode.flat => opFlat
  | Mode.op, Mode.sharp => opSharp
  | Mode.op, Mode.op => oppositeEquivalence.counitIso

def compLock (ν μ : Mode) : lock.{u} ν ⋙ lock μ ≅ lock (ν ⋆ μ) :=
  (asIso ((conjugateEquiv ((adj ν).comp (adj μ)) (adj (ν ⋆ μ))).symm
    (compose ν μ).hom)).symm

def change {μ ν : Mode} (h : Cell μ ν) : read.{u} μ ⟶ read ν := by
  cases μ <;> cases ν <;> first
    | exact 𝟙 _
    | exact counit
    | exact unit
    | exact flatToOp
    | exact opToSharp
    | exact counit ≫ unit
    | simp [Cell] at h

def key {μ ν : Mode} (h : Cell μ ν) : lock.{u} ν ⟶ lock μ :=
  (conjugateEquiv (adj μ) (adj ν)).symm (change h)

theorem transpose {μ ν : Mode} {Γ X : Cubes.{u}} (h : Cell μ ν)
    (x : (lock μ).obj Γ ⟶ X) :
    (adj ν).homEquiv _ _ ((key h).app Γ ≫ x) =
      (adj μ).homEquiv _ _ x ≫ (change h).app X := by
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit, Category.assoc, (change h).naturality,
    ← Category.assoc, unit_conjugateEquiv_symm (adj μ) (adj ν), Category.assoc, Functor.map_comp]
  rfl

theorem transpose_comp (ν μ : Mode) {Γ X : Cubes.{u}}
    (x : (lock μ).obj ((lock ν).obj Γ) ⟶ X) :
    (adj (ν ⋆ μ)).homEquiv _ _ ((compLock ν μ).inv.app Γ ≫ x) =
      (adj ν).homEquiv _ _ ((adj μ).homEquiv _ _ x) ≫ (compose ν μ).hom.app X := by
  let a := (adj ν).comp (adj μ)
  have e : (adj ν).homEquiv Γ _ ((adj μ).homEquiv _ _ x) = a.homEquiv Γ X x := by
    unfold a; rw [Adjunction.comp_homEquiv]
    rfl
  rw [e,Adjunction.homEquiv_unit,Adjunction.homEquiv_unit, Category.assoc,
    (compose ν μ).hom.naturality, ← Category.assoc,
    unit_conjugateEquiv_symm a (adj (ν ⋆ μ)), Category.assoc, Functor.map_comp]
  rfl

end ModeAction
end RSTT.Triangulated.Context
