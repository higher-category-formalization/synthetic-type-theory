import TriangulatedModel.FamilyProduct

/-!
# Applying an equivalence to the dependent third component

The action on each value preserves the chosen pair of parameters.
We record its evaluation and weak equivalence on the total display.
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


namespace HomotopyPushout.Family
open Universe Universe.Split
variable {B : Cubes.{u}} {A H K L : Over B}
variable {Z V : Over (pullback H.hom A.hom)}


open Section

variable (i : Z ⟶ V)

def mapped : total Z ⟶ total V :=
  Over.homMk (post (index H A) i).left (by
    change (post (index H A) i).left ≫ (sections V).hom ≫ H.hom =
      (sections Z).hom ≫ H.hom
    rw [← Category.assoc,Over.w])

theorem mapped_parameter : mapped i ≫ parameter V = parameter Z :=
  Over.OverMorphism.ext (Over.w (post (index H A) i))

theorem mapped_weak [Fibration Z.hom] [Fibration V.hom] [WeakEquivalence i.left] :
    WeakEquivalence (mapped i).left := post_weak (index H A) i

theorem post_eval :
    changeBase (post (index H A) i) (index H A) ≫ Products.ev (first H A) V.hom =
      Products.ev (first H A) Z.hom ≫ i.left := by
  have e := run_post (index H A) i (𝟙 _)
  rw [Category.id_comp] at e
  have t := run_natural (X := index H A) V (post (index H A) i) (𝟙 _)
  rw [Category.comp_id,e] at t
  exact t.symm

theorem mapped_lifted (m : K ⟶ total Z) :
    lifted V (m ≫ mapped i) =
      lifted Z m ≫ changeBase (post (index H A) i) (index H A) := by
  apply pullback.hom_ext
  · have e : changeBase (post (index H A) i) (index H A) ≫
        pullback.fst (sections V).hom (first H A) =
        pullback.fst (sections Z).hom (first H A) ≫ (mapped i).left :=
      change_first (post (index H A) i) (index H A)
    rw [Category.assoc,e,← Category.assoc, lifted,lifted,
      pullback.lift_fst,pullback.lift_fst,Category.assoc]
    rfl
  · have e : changeBase (post (index H A) i) (index H A) ≫
        pullback.snd (sections V).hom (first H A) =
        pullback.snd (sections Z).hom (first H A) :=
      change_second (post (index H A) i) (index H A)
    rw [Category.assoc,e,lifted,lifted,pullback.lift_snd,pullback.lift_snd,
      Category.assoc,mapped_parameter]

theorem mapped_value (m : K ⟶ total Z) :
    value V (m ≫ mapped i) = value Z m ≫ i.left := by
  rw [value,value,mapped_lifted,Category.assoc,post_eval,Category.assoc]

theorem fibration [Fibration H.hom] [Fibration A.hom] [Fibration Z.hom] :
    Fibration (total Z).hom := by
  have : Fibration (first H A) := (fibration_iff _).mpr
    ((fibrations _).of_isPullback (IsPullback.of_hasPullback H.hom A.hom).flip
      (mem_fibrations A.hom))
  have : Fibration (sections Z).hom := Products.fibration (first H A) Z.hom
  exact inferInstanceAs (Fibration ((sections Z).hom ≫ H.hom))

end HomotopyPushout.Family
end RSTT.Triangulated
