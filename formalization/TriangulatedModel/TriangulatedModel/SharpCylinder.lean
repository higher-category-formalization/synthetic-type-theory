import TriangulatedModel.SharpGlue

/-!
# The vertical cylinder

Taking the product with a vertical weight commutes with arbitrary
change of parameter and preserves sharpness. In the interval case,
both endpoints are sections over the original base.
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
variable {B : Cubes.{u}} {A X Y Z : Over B}

open MonoidalCategory CartesianMonoidalCategory

variable (K : Cubes.{u}) (A : Over B)

abbrev tensor := Over.mk (CartesianMonoidalCategory.snd K A.left ≫ A.hom)
def away : tensor K A ⟶ A := Over.homMk (CartesianMonoidalCategory.snd K A.left) rfl

theorem square {D E : Cubes.{u}} (f : D ⟶ E) :
    IsPullback (K ◁ f) (CartesianMonoidalCategory.snd K D) (CartesianMonoidalCategory.snd K E) f := by
  refine IsPullback.mk' (whiskerLeft_snd _ _) ?_ ?_
  · intro T a b e h
    apply CartesianMonoidalCategory.hom_ext _ _ _ h
    have c := congrArg (· ≫ CartesianMonoidalCategory.fst K E) e
    rw [Category.assoc,Category.assoc,whiskerLeft_fst] at c
    exact c
  · intro T a b e
    refine ⟨lift (a ≫ CartesianMonoidalCategory.fst K E) b,?_,lift_snd _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,whiskerLeft_fst,lift_fst]
    · rw [Category.assoc,whiskerLeft_snd,← Category.assoc,lift_snd,e]

abbrev projection (X : Over B) := changeBase (away K A) X

theorem under (X : Over B) :
    IsPullback (first (tensor K A) X) (projection K A X) (away K A).left (first A X) :=
  change_square (away K A) X

def swap (X : Over B) : K ⊗ pullback A.hom X.hom ≅ pullback (tensor K A).hom X.hom :=
  (square K (first A X)).isoPullback ≪≫ (under K A X).isoPullback.symm

theorem swap_first (X : Over B) :
    (swap K A X).hom ≫ first (tensor K A) X = K ◁ first A X := by
  unfold swap
  rw [Iso.trans_hom, Iso.symm_hom,Category.assoc,(under K A X).isoPullback_inv_fst]
  exact (square K _).isoPullback_hom_fst

theorem swap_second (X : Over B) :
    (swap K A X).hom ≫ projection K A X = CartesianMonoidalCategory.snd _ _ := by
  unfold swap
  rw [Iso.trans_hom, Iso.symm_hom,Category.assoc,(under K A X).isoPullback_inv_snd]
  exact (square K _).isoPullback_hom_snd

theorem swap_natural (i : X ⟶ Y) :
    (swap K A X).hom ≫ ((act i).app (tensor K A)).left =
      K ◁ ((act i).app A).left ≫ (swap K A Y).hom := by
  apply (under K A Y).hom_ext
  · rw [Category.assoc,act_first,swap_first,Category.assoc,swap_first,
      ← whiskerLeft_comp,act_first]
  · have e : ((act i).app (tensor K A)).left ≫ projection K A Y =
        projection K A X ≫ ((act i).app A).left := natural i (away K A)
    rw [Category.assoc,e,← Category.assoc,swap_second,Category.assoc,swap_second]
    exact (whiskerLeft_snd K ((act i).app A).left).symm

theorem tensor_sharp (h : Sharp A) : Sharp (tensor K A) := by
  intro X Y i w
  have : WeakEquivalence (K ◁ ((act i).app A).left) :=
    ((mem_trivialCofibrations_iff _).mp ((Simplicial.hom_quillen K).map_trivialCofibration
      _ (acyclic h i w))).2
  exact weakEquivalence_of_precomp_of_fac (swap_natural K A i)

abbrev weight := constant.obj pathWeight.{u}
abbrev cyl := tensor weight A

def endPoint (b : Bool) (E : Cubes.{u}) : E ⟶ weight ⊗ E :=
  (λ_ E).inv ≫ (constant.map (Identity.vertex b) ▷ E)

theorem endPoint_snd (b : Bool) (E : Cubes.{u}) :
    endPoint b E ≫ CartesianMonoidalCategory.snd _ _ = 𝟙 _ := by
  rw [endPoint,Category.assoc,whiskerRight_snd]
  exact (λ_ E).inv_hom_id

def enter (b : Bool) : A ⟶ cyl A :=
  Over.homMk (endPoint b A.left) (by
    change endPoint _ _ ≫ CartesianMonoidalCategory.snd _ _ ≫ _ = _
    rw [← Category.assoc,endPoint_snd,Category.id_comp])

instance enter_mono (b : Bool) : Mono (enter A b).left :=
  mono_of_mono_fac (endPoint_snd b A.left)

end HomotopyPushout
end RSTT.Triangulated
