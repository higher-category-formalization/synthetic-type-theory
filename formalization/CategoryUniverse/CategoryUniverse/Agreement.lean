import CategoryUniverse.Mapping

/-! Identify the derived comparison with the map on right mapping spaces
of the very same simplicial functor. -/
open CategoryTheory HomotopicalAlgebra MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial
namespace RSTT.CategoryUniverse.Mapping
open Grothendieck.Straightening Grothendieck.Straightening.Strictification
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option maxRecDepth 5000
attribute [local instance] kanQuillenModelCategory
attribute [local instance] MarkedSSet.sharpSliceOrdinaryEnrichment
attribute [local instance] MarkedSimplicialPresheafDiagram.sharpDiagramOrdinaryEnrichment
attribute [local instance] Enriched.sliceModel Enriched.diagramModel
attribute [local instance] presentation_quasicategory cocart_quasicategory funCat_quasicategory
open MonoidalCategory

theorem post {A D E : SSet.{u}} {f g : A ⟶ D} (p : D ⟶ E)
    (e : Nonempty (SSet.Homotopy f g)) :
    Nonempty (SSet.Homotopy (f ≫ p) (g ≫ p)) := by
  obtain ⟨h⟩ := e
  refine ⟨⟨h.h ≫ p,?_,?_,?_⟩⟩
  · rw [← Category.assoc,h.h₀]; rfl
  · rw [← Category.assoc,h.h₁]; rfl
  · ext t x; exact x.1.property.elim

theorem comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x y : X _⦋0⦌) :
    rightMappingSpaceMap (f ≫ g) x y = rightMappingSpaceMap f x y ≫
      rightMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) := by
  apply (rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  have e : (rightMappingSpaceHomEquiv _ _ _ (rightMappingSpaceMap f x y ≫
      rightMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))).val =
      (rightMappingSpaceHomEquiv _ x y (𝟙 _)).val ≫ f ≫ g := by
    rw [rightMappingSpaceMap_homEquiv,← Category.id_comp (rightMappingSpaceMap f x y),
      rightMappingSpaceMap_homEquiv,Category.assoc]
  rw [← Category.id_comp (rightMappingSpaceMap (f ≫ g) x y),rightMappingSpaceMap_homEquiv]
  exact e.symm

variable (B : SSet.{u})
def realization := bifibrantRightSimplicialFunctor (Enriched.adjunction B.op)
    (MarkedSSet.isCofibrant_markedSSetOver _ (Enriched.models B.op).sliceCof)

variable (x y : (Presentation B.op) _⦋0⦌)

abbrev landing (x : (Presentation B.op) _⦋0⦌) := (realize B).app (op ⦋0⦌) x

def action := LeanFormalizations.Quasicategories.RightMappingComparison.homMap (realization B)
  (coherentNerveVertexEquiv_naturality (realization B) x).symm
  (coherentNerveVertexEquiv_naturality (realization B) y).symm

theorem action_eq : action B x y ≫ homToRightMappingSpace (landing B x) (landing B y) =
    homToRightMappingSpace x y ≫ rightMappingSpaceMap (realize B) x y :=
  (homToRightMappingSpace_naturality (realization B) x y).symm

theorem agreement (s t : (FunCat B) _⦋0⦌) :
    Nonempty (SSet.Homotopy
      (rectifyHom B s t ≫ action B (resolve B s) (resolve B t) ≫
        homToRightMappingSpace (landing B (resolve B s)) (landing B (resolve B t)))
      (rightMappingSpaceMap (unstraightenFunctor B) s t)) := by
  rw [action_eq]
  have c : rightMappingSpaceMap (unstraightenFunctor B) s t =
      rightMappingSpaceMap (rectify B).map s t ≫ rightMappingSpaceMap (realize B)
        (resolve B s) (resolve B t) := comp _ _ _ _
  rw [c]
  have h := RSTT.FlatComparison.pre (rightMappingSpaceMap (rectify B).map s t)
    (identifies B (resolve B s) (resolve B t)).choose_spec.2
  rw [Category.comp_id] at h
  have e := post (rightMappingSpaceMap (realize B) (resolve B s) (resolve B t)) h
  rw [rectifyHom,Category.assoc]
  simpa only [Category.assoc] using e

end
end RSTT.CategoryUniverse.Mapping
