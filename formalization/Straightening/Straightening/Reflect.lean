module

public import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
public import HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
import all HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
import all HigherToposTheory.Chapter4.WeakExponentialLimit.InjectiveLimitReflection

/-!
# Reading equivalences from a bifibrant nerve

An isomorphism of vertices of the nerve yields mutually inverse arrows
of the original model category after localization. The proof uses the
comparison via components with the same lift of Hom simplices as in the
original straightening theorem.
-/

public section
open CategoryTheory HomotopicalAlgebra Opposite SSet HigherToposTheory
open HigherToposTheory.WeakExponentialLimit LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

variable {A : Type (u+1)} [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

private theorem representative {X Y : BifibrantObject A}
    (f : (toBifibrantComponents.{u,u+1,u,u+1} A).obj X ⟶
      (toBifibrantComponents.{u,u+1,u,u+1} A).obj Y) :
    ∃ g : X ⟶ Y, (toBifibrantComponents.{u,u+1,u,u+1} A).map g = f :=
  components_map_surjective (X := X) (Y := Y) f

private theorem isIso_of_components (T : EnrichedModelTensors SSet.{u} A)
    {X Y : BifibrantObject A} (i : (toBifibrantComponents.{u,u+1,u,u+1} A).obj X ≅
      (toBifibrantComponents.{u,u+1,u,u+1} A).obj Y) :
    ∃ f : X.obj ⟶ Y.obj, WeakEquivalence f := by
  obtain ⟨f, hf⟩ := representative i.hom
  obtain ⟨g, hg⟩ := representative i.inv
  refine ⟨f.hom, (weakEquivalence_iff_localization_isIso _).2
    ⟨(weakEquivalences A).Q.map g.hom, ?_, ?_⟩⟩
  · have h : (toBifibrantComponents.{u,u+1,u,u+1} A).map (f ≫ g) =
        (toBifibrantComponents.{u,u+1,u,u+1} A).map (𝟙 X) := by
      rw [Functor.map_comp, hf, hg, i.hom_inv_id, CategoryTheory.Functor.map_id]
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact localized_map_eq T (f ≫ g) (𝟙 X) h
  · have h : (toBifibrantComponents.{u,u+1,u,u+1} A).map (g ≫ f) =
        (toBifibrantComponents.{u,u+1,u,u+1} A).map (𝟙 Y) := by
      rw [Functor.map_comp, hg, hf, i.inv_hom_id, CategoryTheory.Functor.map_id]
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact localized_map_eq T (g ≫ f) (𝟙 Y) h

theorem weak_of_vertex_iso (T : EnrichedModelTensors SSet.{u} A)
    {x y : (simplicialNerveFunctor.obj (bifibrantSimplicialCategory.{u,u+1,u,u+1} A)) _⦋0⦌}
    (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    ∃ f : (coherentNerveVertexEquiv (bifibrantSimplicialCategory.{u,u+1,u,u+1} A) x).down.obj ⟶
      (coherentNerveVertexEquiv (bifibrantSimplicialCategory.{u,u+1,u,u+1} A) y).down.obj,
      WeakEquivalence f := by
    rw [coherentNerveVertexEquiv_eval, coherentNerveVertexEquiv_eval]
    exact isIso_of_components T (X := (x.obj ⟨⟨0⟩⟩).down) (Y := (y.obj ⟨⟨0⟩⟩).down)
      ((nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u+1}
        (bifibrantSimplicialCategory.{u,u+1,u,u+1} A))).mapIso i)

end RSTT.Grothendieck.Straightening
