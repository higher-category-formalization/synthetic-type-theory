import CategoryUniverse.Transfer
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

/-! The literal derived Hom and the right mapping space in the
ordinary functor category. -/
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

theorem right {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {f : X ⟶ Y} (hf : SimplicialMap.IsCategoricalEquivalence f) (x y : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap f x y) :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse
    ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap f).mp
      ((SimplicialMap.isGeometricEquivalence_iff f).mp hf).1 x y)

variable (B : SSet.{u})

theorem ordinary (x y : (FunCat B) _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap (unstraightenFunctor B) x y) :=
  right (unstraighten_equivalence B) x y

abbrev strict := bifibrantSimplicialCategory.{u,u+1,u,u+1} (Enriched.Diagrams B.op)

variable (x y : (Presentation B.op) _⦋0⦌)

abbrev obj (x : (Presentation B.op) _⦋0⦌) := coherentNerveVertexEquiv (strict B) x
abbrev derived := obj B x ⟶[SSet.{u+1}] obj B y

theorem kan : (derived B x y).KanComplex := by
  let T := MarkedSimplicialPresheafDiagram.sharpDiagramEnrichedModelTensors
    (Enriched.models B.op).diagCof (Enriched.models B.op).diagWeak (Enriched.models B.op).diagFib
  have : ((obj B x).down.obj ⟶[SSet.{u}] (obj B y).down.obj).KanComplex :=
    (isFibrant_iff _).mp (T.hom_isFibrant
      (X := (obj B x).down.obj) (Y := (obj B y).down.obj))
  change ((SSet.uliftFunctor.{u+1,u}).obj
    ((obj B x).down.obj ⟶[SSet.{u}] (obj B y).down.obj)).KanComplex
  infer_instance

def diagram : derived B x y ⟶ rightMappingSpace
    ((covariant B).app (op ⦋0⦌) x) ((covariant B).app (op ⦋0⦌) y) :=
  homToRightMappingSpace x y ≫ rightMappingSpaceMap (covariant B) x y

theorem identifies :
    HasSimplicialHomotopyInverse (homToRightMappingSpace x y) :=
  letI := kan B x y
  hasSimplicialHomotopyInverse_homToRightMappingSpace x y

theorem derived_weak : simplicialGeometricWeakEquivalences (diagram B x y) := by
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      (identifies B x y))
    (right (covariant_equivalence B) x y)

theorem composed : simplicialGeometricWeakEquivalences
    (diagram B x y ≫ rightMappingSpaceMap (unstraightenFunctor B) _ _) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _ (derived_weak B x y) (ordinary B _ _)



/-- Maps for an arbitrary pair of ordinary diagrams, using the precise
projective representatives chosen by the unstraightening functor. -/
abbrev resolve (s : (FunCat B) _⦋0⦌) := (rectify B).map.app (op ⦋0⦌) s

def rectifyHom (s t : (FunCat B) _⦋0⦌) :
    rightMappingSpace s t ⟶ derived B (resolve B s) (resolve B t) :=
  rightMappingSpaceMap (rectify B).map s t ≫
    (identifies B (resolve B s) (resolve B t)).choose

theorem rectifyHom_weak (s t : (FunCat B) _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rectifyHom B s t) := by
  have h := identifies B (resolve B s) (resolve B t)
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (right (rectify B).equivalence s t)
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      ⟨_,h.choose_spec.2,h.choose_spec.1⟩)

theorem to_slice (s t : (FunCat B) _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rectifyHom B s t ≫
      SSet.uliftFunctor.{u+1,u}.map ((Enriched.unstraightening B.op).map
        (obj B (resolve B s)).down.obj (obj B (resolve B t)).down.obj)) :=
  simplicialGeometricWeakEquivalences.comp_mem _ _ (rectifyHom_weak B s t)
    ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).mpr
      (Enriched.mapping_weak _ (obj B (resolve B s)).down (obj B (resolve B t)).down))

/-- We may instead index by the complete Segal presentation of a
quasicategory. The resulting comparison uses the counit restriction. -/
def reedy := read (Grothendieck.Straightening.lift.obj B) catInfinity.{u} ≫ unstraightenFunctor B

theorem reedy_equivalence [B.Quasicategory] :
    SimplicialMap.IsCategoricalEquivalence (reedy B) := by
  have : (Grothendieck.Straightening.lift.obj B).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff B).mpr inferInstance
  exact (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (faithful (Grothendieck.Straightening.lift.obj B) catInfinity)).comp (unstraighten_equivalence B)


end
end RSTT.CategoryUniverse.Mapping
