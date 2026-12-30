import TriangulatedModel.UnaryLocality

/-!
# Computing the slice constant-function map as a split lambda

The source and target families can be arbitrary. We compare
application as a slice exponential with the display-level
lambda over the same context.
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


variable {X : Cubes.{u}}

theorem eval_constant (W D : Over X) :
    (product W).map (constantMap W D) ≫ ev W D = fst W D := by
  rw [ev,← Adjunction.homEquiv_counit,constantMap,Equiv.symm_apply_apply]

abbrev shownAs (A : Family X) : Over X := Over.mk A.projection

def presentation (A : Family X) : Presents A (shownAs A) := ⟨A.coord,A.square⟩

theorem presentation_id (A : Family X) : (presentation A).toTotal.hom = 𝟙 A.total := by
  apply A.square.hom_ext
  · exact (Presents.value _).trans (Category.id_comp _).symm
  · exact (Presents.projection _).trans (Category.id_comp _).symm

variable (W D : Family X) (d : D.Value)

abbrev exponential := (presentation W).function (presentation D)
abbrev constant := constantMap (shownAs W) (shownAs D)

def lambda : (arrow W D).Value :=
  W.lam _ (substitute d W.projection)

def asMap : (arrow W D).Value :=
  ⟨D.graph d ≫ (constant W D).left ≫ (exponential W D).coord,by
    rw [Category.assoc,Category.assoc,(exponential W D).square.w,
      ← Category.assoc (constant W D).left,Over.w]
    exact D.graph_projection_assoc _ _⟩

def withVar : W.total ⟶ pullback D.projection W.projection :=
  pullback.lift (W.projection ≫ D.graph d) (𝟙 W.total)
    (by rw [Category.assoc,Family.graph_projection,Category.comp_id,Category.id_comp])

abbrev inner :=
  Products.compareArg ((presentation W).input_square D)
    ((presentation W).output_square (presentation D))

theorem inner_left :
    inner W D ≫ pullback.fst (W.pi (D.pull W.projection)).d.p
      (W.d.input (D.pull W.projection).d) =
      first (maps (shownAs W) (shownAs D)) (shownAs W) ≫ (exponential W D).coord :=
  Products.compareArg_fst ((presentation W).input_square D)
    ((presentation W).output_square (presentation D))

theorem inner_right :
    inner W D ≫ pullback.snd (W.pi (D.pull W.projection)).d.p
      (W.d.input (D.pull W.projection).d) =
      Universe.Split.second (maps (shownAs W) (shownAs D)) (shownAs W) ≫
        (presentation W).toTotal.hom ≫ W.input (D.pull W.projection) :=
  Products.compareArg_snd ((presentation W).input_square D)
    ((presentation W).output_square (presentation D))

theorem plug_map :
    W.plug _ (asMap W D d) =
      withVar W D d ≫ changeBase (constant W D) (shownAs W) ≫ inner W D := by
  apply pullback.hom_ext
  · rw [Family.plug_fst,Category.assoc,Category.assoc,inner_left,
      ← Category.assoc (changeBase _ _),change_first]
    change W.projection ≫ D.graph d ≫ (constant W D).left ≫ _ =
      _ ≫ (pullback.fst D.projection W.projection ≫ (constant W D).left) ≫ _
    rw [← Category.assoc (withVar W D d),← Category.assoc (withVar W D d),
      withVar,pullback.lift_fst,Category.assoc,Category.assoc]
  · rw [Family.plug_snd,Category.assoc,Category.assoc,inner_right,
      ← Category.assoc (changeBase _ _),change_second]
    change _ = _ ≫ pullback.snd D.projection W.projection ≫ (presentation W).toTotal.hom ≫ _
    rw [presentation_id,← Category.assoc (withVar W D d),withVar,pullback.lift_snd]
    exact ((Category.id_comp _).trans (Category.id_comp _)).symm

theorem evaluate_inner :
    inner W D ≫ W.evaluate (D.pull W.projection) ≫ Display.result W.d (D.pull W.projection).d =
      (ev (shownAs W) (shownAs D)).left ≫ D.coord :=
  (presentation W).evaluate (presentation D)

theorem evaluation :
    changeBase (constant W D) (shownAs W) ≫ (ev (shownAs W) (shownAs D)).left =
      pullback.fst D.projection W.projection :=
  congrArg Over.Hom.left (eval_constant (shownAs W) (shownAs D))

theorem asMap_body : W.body _ (asMap W D d) = substitute d W.projection := by
  apply Subtype.ext
  change W.plug _ _ ≫ W.evaluate (D.pull W.projection) ≫
    Display.result W.d (D.pull W.projection).d = W.projection ≫ d.val
  rw [plug_map,Category.assoc,Category.assoc,evaluate_inner,
    ← Category.assoc (changeBase _ _),evaluation,← Category.assoc (withVar W D d),
    withVar,pullback.lift_fst,Category.assoc,Family.graph_coord]

theorem asMap_lambda : asMap W D d = lambda W D d := by
  rw [lambda,← asMap_body,Family.eta]

theorem asMap_beta (w : W.Value) :
    (W.app _ (asMap W D d) w).val = d.val := by
  rw [asMap_lambda,lambda,Family.app_beta]
  exact Family.graph_projection_assoc _ _ _

end Unary
end StrictFlat
end Context
end RSTT.Triangulated
