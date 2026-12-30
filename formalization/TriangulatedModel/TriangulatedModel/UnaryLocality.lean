import TriangulatedModel.FiberMap
import TriangulatedModel.StrictCubeCriterion

/-!
# Locality at an invertible display

The constant-function map is the transpose of the first
projection over the parameter. If the constraint is invertible
then the projection is invertible after every base change.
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

namespace Unary
open Universe.Split

variable {X : Cubes.{u}} (W D : Over X)

def constantMap : D ⟶ maps W D :=
  (adj W).homEquiv D D (fst W D)

theorem natural {Z : Over X} (f : Z ⟶ D) :
    f ≫ constantMap W D = (adj W).homEquiv Z D (fst W Z ≫ f) := by
  have e : (product W).map f ≫ fst W D = fst W Z ≫ f :=
    Over.OverMorphism.ext (change_first f W)
  rw [constantMap,← Adjunction.homEquiv_naturality_left,e]

theorem const_iso [IsIso W.hom] : IsIso (constantMap W D) := by
  apply isIso_of_yoneda_map_bijective
  intro Z
  have h : IsIso ((Over.forget X).map (fst W Z)) :=
    (IsPullback.of_hasPullback Z.hom W.hom).isIso_fst_of_isIso
  have : IsIso (fst W Z) := isIso_of_reflects_iso (fst W Z) (Over.forget _)
  let r := (Iso.homCongr (asIso (fst W Z)).symm (Iso.refl D)).trans ((adj W).homEquiv Z D)
  suffices e : (fun f => f ≫ constantMap W D) = r from e ▸ r.bijective
  funext f
  rw [natural]
  change _ = (adj W).homEquiv _ _ (fst W Z ≫ f ≫ 𝟙 _)
  rw [Category.comp_id]

instance [IsIso W.hom] [Fibration D.hom] : Fibration (maps W D).hom := by
  have := const_iso W D
  have : IsIso (constantMap W D).left := (Over.forget _).map_isIso (constantMap W D)
  rw [show (maps W D).hom = inv (constantMap W D).left ≫ D.hom by
    rw [← Over.w (constantMap W D),IsIso.inv_hom_id_assoc]]
  infer_instance

variable [IsIso W.hom] [Fibration D.hom]

def law : Family X :=
  ⟨⟨_,_,Fibers.proof (constantMap W D),Fibers.proof_fibration _⟩,𝟙 X⟩

theorem valid : trivialFibrations _ (law W D).projection := by
  have := const_iso W D
  have : IsIso (constantMap W D).left := (Over.forget _).map_isIso (constantMap W D)
  exact Fibers.unique (constantMap W D) (𝟙 X) (Fibers.total _ _)

end Unary
end StrictFlat
end Context
end RSTT.Triangulated
