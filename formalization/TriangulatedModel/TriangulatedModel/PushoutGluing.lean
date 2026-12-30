import TriangulatedModel.ProductTag
import TriangulatedModel.PushoutConstructors
import TriangulatedModel.IdentityTag

/-!
# The split gluing type agrees with all paths of the cylinder

Universe names describe the two function applications. Their split
identity type represents the same paths. Dependent abstraction turns
the identity comparison into a cartesian comparison of gluing types.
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

open Branches Transport

namespace Rule.Term

theorem split_beta (A : Context.Family B) (C : Context.Family A.total)
    {D : Cubes.{u+1}} {q : D ⟶ A.total} {i : D ⟶ C.d.E}
    (s : IsPullback i q C.d.p C.name) (e : Term q) :
    (A.body C (A.piValue C (bind A.projection q e).val s (bind _ _ e).over)).val =
      e.val ≫ i := by
  rw [Context.Family.piValue_beta]
  let x := bind A.projection q e
  let m : A.total ⟶ pullback (𝟙 B) A.projection :=
    pullback.lift A.projection (𝟙 _) (by rw [Category.comp_id,Category.id_comp])
  let n : pullback (𝟙 B) A.projection ⟶ pullback (Products.display A.projection q) A.projection :=
    Products.argument A.projection x.over
  have f : n ≫ pullback.fst _ _ = pullback.fst _ _ ≫ x.val := pullback.lift_fst _ _ _
  have g : n ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have z : n ≫ Products.ev A.projection q = pullback.snd _ _ ≫ e.val :=
    (Products.ev_reindex _ _ _ x.val x.over).trans (beta _ _ e)
  have w : A.applyHere x.val x.over = m ≫ n := by
    apply pullback.hom_ext
    · rw [Category.assoc,f]
      exact (pullback.lift_fst _ _ _).trans
        (congrArg (· ≫ x.val) (show m ≫ pullback.fst _ _ = A.projection from
          pullback.lift_fst _ _ _).symm |>.trans (Category.assoc _ _ _))
    · rw [Category.assoc,g]
      exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  rw [w,Category.assoc,← Category.assoc n,z]
  dsimp only [m]
  rw [Category.assoc,pullback.lift_snd_assoc,Category.id_comp]

end Rule.Term

namespace Primitive.Constructors

abbrev path := T.{u}.identity start finish
abbrev glueType := center.{u}.pi path
abbrev geometric := VariableGlue.atPoint Spans.f.{u} Spans.g Q
abbrev pathTag := Identity.tag Spans.decoded.{u}
  (src Spans.f Spans.g Q) (tgt Spans.f Spans.g Q) (path_over Spans.f Spans.g Q)

theorem path_name :
    path.{u}.name = Identity.label Spans.decoded
      (src Spans.f Spans.g Q) (tgt Spans.f Spans.g Q) (path_over Spans.f Spans.g Q) := by
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans
      (start_value.trans (Identity.label_fst _ _ _ _).symm)
  · exact (pullback.lift_snd _ _ _).trans
      (finish_value.trans (Identity.label_snd _ _ _ _).symm)

theorem path_square : IsPullback pathTag.{u} geometric.hom path.d.p path.name := by
  rw [path_name]
  exact Identity.tag_square _ _ _ _

abbrev glueTag := center.{u}.piTag path path_square

theorem glue_square : IsPullback glueTag.{u} G.d.p glueType.d.p glueType.name :=
  center.piTag_square path path_square

def glue : glueType.{u}.Value :=
  center.piValue path Spans.gluing.val path_square Spans.gluing.over

theorem glue_beta :
    (center.{u}.body path glue).val = gluePath Spans.f Spans.g Q ≫ pathTag :=
  Rule.Term.split_beta center path path_square (Rule.glueAt _ _ _)

theorem trace :
    Identity.unroll Universe.generic.{u} (center.body path glue).val =
      pathMap Spans.f Spans.g Q ≫ Spans.pushout.classify := by
  rw [glue_beta,pathTag,Identity.tag_trace,Identity.trace,gluePath_value,
    MonoidalClosed.uncurry_curry]

end Primitive.Constructors
end HomotopyPushout
end RSTT.Triangulated
