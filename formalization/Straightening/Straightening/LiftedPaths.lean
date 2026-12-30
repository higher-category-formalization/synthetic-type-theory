module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
import all HigherToposTheory.Chapter3.BicartesianDualClassification

/-! # Homotopy invariance of evaluation with parameters -/

public section

open CategoryTheory MonoidalClosed MonoidalCategory SSet HigherToposTheory
open LeanFormalizations.Quasicategories BraidedCategory
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening

set_option backward.isDefEq.respectTransparency false

theorem tensor_post {X Y Z K : SSet.{u}} [Y.Quasicategory] [Z.Quasicategory]
    {f g : X ⟶ Y} (h : AreHomotopic f g) (a : K ⊗ Y ⟶ Z) :
    AreHomotopic (K ◁ f ≫ a) (K ◁ g ≫ a) := by
  have : (functorSimplicialSet K Z).Quasicategory := functorSimplicialSet_quasicategory _ _
  rw [areHomotopic_iff_areLeftHomotopic, ← areLeftHomotopic_curry_iff,
    ← areHomotopic_iff_areLeftHomotopic, curry_natural_left, curry_natural_left]
  exact h.comp_right _

private theorem tensor_pre {X Y Z K : SSet.{u}} [Y.Quasicategory] [Z.Quasicategory]
    {f g : X ⟶ Y} (h : AreHomotopic f g) (a : Y ⊗ K ⟶ Z) :
    AreHomotopic (f ▷ K ≫ a) (g ▷ K ≫ a) := by
  have k := (tensor_post h ((β_ K Y).hom ≫ a)).comp_left (β_ X K).hom
  rw [← braiding_naturality_left_assoc, ← braiding_naturality_left_assoc,
    SymmetricCategory.symmetry_assoc] at k
  exact k

private theorem unit_points {X Y : SSet.{u}} [Y.Quasicategory]
    {f g : X ⟶ Y} (h : AreHomotopic f g) :
    AreHomotopic (curry' f) (curry' g) := by
  have : ((ihom X).obj Y).Quasicategory := functorSimplicialSet_quasicategory X Y
  exact (areHomotopic_iff_areLeftHomotopic _ _).2
    ((areLeftHomotopic_curry_iff _ _).2 ((areHomotopic_iff_areLeftHomotopic _ _).1
      (h.comp_left (ρ_ X).hom)))

theorem specialize_lifted {X Y : SSet.{u}} [Y.Quasicategory]
    {f g : X ⟶ Y} (h : AreHomotopic f g) {K Z : SSet.{u+1}} [Z.Quasicategory]
    (a : functorSimplicialSet ((SSet.uliftFunctor.{u+1,u}).obj X)
      ((SSet.uliftFunctor.{u+1,u}).obj Y) ⊗ K ⟶ Z) :
    AreHomotopic (curry' ((SSet.uliftFunctor.{u+1,u}).map f) ▷ K ≫ a)
      (curry' ((SSet.uliftFunctor.{u+1,u}).map g) ▷ K ≫ a) := by
  let L := SSet.uliftFunctor.{u+1,u}
  have : (L.obj Y).Quasicategory := (quasicategory_ulift_iff Y).2 inferInstance
  have : ((ihom (L.obj X)).obj (L.obj Y)).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact tensor_pre (unit_points (BicartesianDualClassification.areHomotopic_ulift_iff.2 h)) a

end RSTT.Grothendieck.Straightening
