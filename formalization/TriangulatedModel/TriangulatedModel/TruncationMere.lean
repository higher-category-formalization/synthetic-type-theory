import TriangulatedModel.TruncationCover
import TriangulatedModel.Contractible

/-!
# Propositional fibers

The display is Π x, Π y, x = y, using the identity objects of the
model. A local element of such a fiber makes the fibration trivial
over the entire region covered by that element.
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


namespace Truncation
open Universe


variable {E B X Y S : Cubes.{u}} (p : E ⟶ B)

abbrev mere := Products.result p (Contracts.center p)

instance [Fibration p] : Fibration (mere p).hom := by
  have : Fibration (Identity.left p) := (fibration_iff _).mpr
    ((fibrations _).of_isPullback (IsPullback.of_hasPullback p p).flip (mem_fibrations _))
  have : Fibration (Identity.eval p) := Identity.fibration _ _ _ _
  have : Fibration (Contracts.center p) := Products.fibration _ _
  exact Products.fibration _ _

def uniquePath [Mono p] : pullback p p ⟶ Identity.Path p :=
  Identity.left p ≫ Identity.refl p

theorem over_pair [Mono p] : uniquePath p ≫ Identity.eval p = 𝟙 _ := by
  rw [uniquePath,Category.assoc,Identity.refl_over]
  apply pullback.hom_ext
  · rw [Category.assoc,Category.id_comp]
    exact (congrArg (Identity.left p ≫ ·) (pullback.lift_fst _ _ _)).trans (Category.comp_id _)
  · rw [Category.assoc,Category.id_comp]
    exact ((congrArg (Identity.left p ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Category.comp_id _)).trans ((cancel_mono p).mp pullback.condition)

def centered [Mono p] (x : X ⟶ E) : X ⟶ Contracts.object p :=
  Products.abstraction (Identity.left p) (Identity.eval p) x
    (pullback.snd _ _ ≫ uniquePath p) (by rw [Category.assoc,over_pair,Category.comp_id])

theorem centered_eq [Mono p] (x : X ⟶ E) : centered p x ≫ Contracts.center p = x :=
  Products.abstraction_over _ _ _ _ _

def proof [Mono p] (x : X ⟶ B) : X ⟶ (mere p).left :=
  Products.abstraction p (Contracts.center p) x (centered p _) (centered_eq p _)

theorem proof_eq [Mono p] (x : X ⟶ B) : proof p x ≫ (mere p).hom = x :=
  Products.abstraction_over _ _ _ _ _

theorem trivial [Fibration p] {a : Y ⟶ E} {q : Y ⟶ X} {x : X ⟶ B}
    (s : IsPullback a q p x) (d : X ⟶ (mere p).left) (w : d ≫ (mere p).hom = x)
    (i : S ⟶ X) [Epi i] (g : S ⟶ E) (e : g ≫ p = i ≫ x) :
    trivialFibrations _ q := by
  have : Fibration q := (fibration_iff _).mpr ((fibrations _).of_isPullback s (mem_fibrations _))
  let t := (IsPullback.of_hasPullback i q).flip
  apply trivial_cover t
  let z := pullback.lift i g e.symm
  let y := Products.evaluate p (Contracts.center p) x d w
  have yh : y ≫ Contracts.center p = pullback.snd x p := Products.evaluate_over _ _ _ _ _
  apply Contracts.sound p (t.paste_horiz s) (z ≫ y)
  change (z ≫ y) ≫ Contracts.center p ≫ p = _
  rw [Category.assoc,← Category.assoc y,yh,← Category.assoc]
  exact (congrArg (· ≫ p) (pullback.lift_snd _ _ _)).trans e

end Truncation
end RSTT.Triangulated
