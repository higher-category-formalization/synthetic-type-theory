import TriangulatedModel.UnaryLambda

/-!
# The constant-function map at an arbitrary argument

After substitution, the argument in D can be genuinely new.
Compute the body with the projection of the pulled-back W
and compute both applications to this new data.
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


variable {X Y : Cubes.{u}} (W D : Family X) (x : Y ⟶ X) (d : (D.pull x).Value)

abbrev output := (D.pull W.projection).pull (W.lift x)

def inserted : (output W D x).Value :=
  ⟨(W.pull x).projection ≫ d.val, by
    change (_ ≫ _) ≫ D.d.p = W.lift x ≫ W.projection ≫ D.name
    have h : d.val ≫ D.d.p = x ≫ D.name := d.2
    rw [Category.assoc,h,Family.lift_projection_assoc]⟩

def constantAt : ((W.pull x).pi (output W D x)).Value :=
  ⟨D.pair x d ≫ (constant W D).left ≫ (exponential W D).coord,by
    change (_ ≫ _ ≫ _) ≫ (arrow W D).d.p = (W.pull x).encode (output W D x)
    rw [Category.assoc,Category.assoc,(exponential W D).square.w,
      ← Category.assoc (constant W D).left,Over.w]
    exact (D.pair_projection_assoc x d _).trans (W.encode_pull _ x).symm⟩

def bothAt : (W.pull x).total ⟶ pullback D.projection W.projection :=
  pullback.lift ((W.pull x).projection ≫ D.pair x d) (W.lift x)
    (by rw [Category.assoc,Family.pair_projection,Family.lift_projection])

theorem plug_at :
    (W.pull x).plug _ (constantAt W D x d) =
      bothAt W D x d ≫ changeBase (constant W D) (shownAs W) ≫ inner W D := by
  have hl : inner W D ≫ pullback.fst ((W.pull x).pi (output W D x)).d.p
        ((W.pull x).d.input (output W D x).d) =
      first (maps (shownAs W) (shownAs D)) (shownAs W) ≫ (exponential W D).coord :=
    inner_left W D
  have hr : inner W D ≫ pullback.snd ((W.pull x).pi (output W D x)).d.p
        ((W.pull x).d.input (output W D x).d) =
      Universe.Split.second (maps (shownAs W) (shownAs D)) (shownAs W) ≫
        (presentation W).toTotal.hom ≫ W.input (D.pull W.projection) :=
    inner_right W D
  apply pullback.hom_ext
  · rw [Family.plug_fst,Category.assoc,Category.assoc,hl,
      ← Category.assoc (changeBase _ _),change_first]
    change (W.pull x).projection ≫ D.pair x d ≫ (constant W D).left ≫ _ =
      _ ≫ (pullback.fst D.projection W.projection ≫ (constant W D).left) ≫ _
    rw [← Category.assoc (bothAt W D x d),← Category.assoc (bothAt W D x d),
      bothAt,pullback.lift_fst,Category.assoc,Category.assoc]
  · rw [Family.plug_snd,Category.assoc,Category.assoc,hr,
      ← Category.assoc (changeBase _ _),change_second]
    change _ = _ ≫ pullback.snd D.projection W.projection ≫ (presentation W).toTotal.hom ≫ _
    rw [presentation_id,← Category.assoc (bothAt W D x d),bothAt,pullback.lift_snd]
    exact (W.input_pull (D.pull W.projection) x).trans
      (congrArg (W.lift x ≫ ·) (Category.id_comp _).symm)

theorem body_at :
    (W.pull x).body _ (constantAt W D x d) = inserted W D x d := by
  apply Subtype.ext
  change (W.pull x).plug (output W D x) (constantAt W D x d) ≫ W.evaluate (D.pull W.projection) ≫
    Display.result W.d (D.pull W.projection).d = (W.pull x).projection ≫ d.val
  rw [plug_at,Category.assoc,Category.assoc,evaluate_inner,
    ← Category.assoc (changeBase _ _),evaluation,← Category.assoc (bothAt W D x d),
    bothAt,pullback.lift_fst,Category.assoc,Family.pair_coord]

theorem lambda_at :
    constantAt W D x d = (W.pull x).lam _ (inserted W D x d) := by
  rw [← body_at,Family.eta]

theorem beta_at (w : (W.pull x).Value) :
    ((W.pull x).app _ (constantAt W D x d) w).val = d.val := by
  rw [lambda_at,Family.app_beta]
  exact Family.graph_projection_assoc _ _ _

end Unary
end StrictFlat
end Context
end RSTT.Triangulated
