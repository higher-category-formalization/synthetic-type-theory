import Straightening.Projective
import Straightening.Small
import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences

/-!
# Straightening as an equivalence of quasicategories

On the cocartesian side we use the Cartesian marked model on the opposite
base. The opposite total space reverses every fiber. We therefore also
compose the classifier with the involution of Cat∞.
-/

open CategoryTheory HomotopicalAlgebra MonoidalClosed SSet HigherToposTheory
open scoped Simplicial

noncomputable section
universe u

namespace RSTT.Grothendieck.Straightening

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory
attribute [local instance] MarkedSSet.sharpSliceOrdinaryEnrichment
attribute [local instance] MarkedSimplicialPresheafDiagram.sharpDiagramOrdinaryEnrichment
attribute [local instance] Enriched.sliceModel Enriched.diagramModel

open Strictification

variable (B : SSet.{u})

/-- The coherent nerve of the sharp enrichment on naturally marked
Cartesian fibrations over Bᵒᵖ. Their markings record the cocartesian
edges before taking opposites. -/
abbrev Cocart := simplicialNerveFunctor.obj
  (bifibrantSimplicialCategory.{u,u+1,u,u+1} (MarkedSSetOver B.op))

/-- The internal hom in simplicial sets, with the base lifted once. -/
abbrev FunCat := functorSimplicialSet (lift.obj B) catInfinity.{u}

private theorem modelNerve (A : Type (u+1)) [Category.{u} A] [ModelCategory A]
    [EnrichedOrdinaryCategory SSet.{u} A] (T : EnrichedModelTensors SSet.{u} A) :
    (simplicialNerveFunctor.obj (bifibrantSimplicialCategory.{u,u+1,u,u+1} A)).Quasicategory := by
  have H : ∀ X Y : bifibrantSimplicialCategory.{u,u+1,u,u+1} A,
      (X ⟶[SSet.{u+1}] Y).KanComplex := fun X Y ↦ by
    have : (X.down.obj ⟶[SSet.{u}] Y.down.obj).KanComplex :=
      (isFibrant_iff _).1 (T.hom_isFibrant (X := X.down.obj) (Y := Y.down.obj))
    change ((SSet.uliftFunctor.{u+1,u}).obj (X.down.obj ⟶[SSet.{u}] Y.down.obj)).KanComplex
    infer_instance
  exact @CategoryTheory.SimplicialNerve.quasicategory
    (ForgetEnrichment SSet.{u+1} (bifibrantSimplicialCategory.{u,u+1,u,u+1} A)) _ _ H

theorem cocart_quasicategory : (Cocart B).Quasicategory :=
  modelNerve (MarkedSSetOver B.op) (MarkedSSet.sharpSliceEnrichedModelTensors B.op
    (Enriched.models B.op).sliceCof (Enriched.models B.op).sliceWeak)

theorem presentation_quasicategory : (Presentation B).Quasicategory :=
  modelNerve (Enriched.Diagrams B)
    (MarkedSimplicialPresheafDiagram.sharpDiagramEnrichedModelTensors
      (Enriched.models B).diagCof (Enriched.models B).diagWeak (Enriched.models B).diagFib)

theorem funCat_quasicategory : (FunCat B).Quasicategory :=
  functorSimplicialSet_quasicategory _ _

/-- The covariant end of the comparison span. -/
def covariant : Presentation B.op ⟶ FunCat B :=
  classifier B.op ≫
    (pre (lift.map (opFunctorCompOpFunctorIso.app B).inv)).app catInfinity ≫
    (ihom (lift.obj B)).map catInfinityOpposite

theorem covariant_equivalence : SimplicialMap.IsCategoricalEquivalence (covariant B) :=
  (classifier_equivalence B.op).comp
    (((SimplicialMap.IsCategoricalEquivalence.of_isIso
      (lift.map (opFunctorCompOpFunctorIso.app B).inv)).functorSimplicialSet_precomp catInfinity).comp
       ((SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          catInfinityOpposite_equivalence).functorSimplicialSet_postcomp _))

/-- The other end is precisely the coherent nerve of the original enriched
marked right adjoint restricted to projectively bifibrant diagrams. -/
def realize : Presentation B.op ⟶ Cocart B := Enriched.nerveMap B.op

theorem realize_equivalence : SimplicialMap.IsCategoricalEquivalence (realize B) :=
  Enriched.nerve_equivalence B.op

/-- A simplicial inverse, with natural equivalences on both composites. -/
structure Inverse {X Y : SSet.{u}} (F : X ⟶ Y) where
  map : Y ⟶ X
  unit : AreHomotopic (F ≫ map) (𝟙 X)
  counit : AreHomotopic (map ≫ F) (𝟙 Y)

namespace Inverse

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {F : X ⟶ Y}

def choose (hF : SimplicialMap.IsCategoricalEquivalence F) : Inverse F :=
  Classical.choice (by
    obtain ⟨g, hg, hk⟩ := (categoricalEquivalences_iff_exists_inverse F).1 hF.categoricalEquivalences
    exact ⟨⟨g, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mpr hg,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mpr hk⟩⟩)

theorem equivalence (G : Inverse F) : SimplicialMap.IsCategoricalEquivalence G.map :=
  .of_categoricalEquivalences _ ((categoricalEquivalences_iff_exists_inverse _).2
    ⟨F, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp G.counit,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).mp G.unit⟩)

end Inverse

attribute [local instance] presentation_quasicategory cocart_quasicategory funCat_quasicategory

/-- A single inverse on the whole quasicategory of diagrams, with all its
higher simplices. -/
def rectify : Inverse (covariant B) := .choose (covariant_equivalence B)

/-- The functor from ordinary covariant diagrams to cocartesian fibrations. -/
def unstraightenFunctor : FunCat B ⟶ Cocart B := (rectify B).map ≫ realize B

theorem unstraighten_equivalence :
    SimplicialMap.IsCategoricalEquivalence (unstraightenFunctor B) :=
  (rectify B).equivalence.comp (realize_equivalence B)

/-- On the projective presentation, this functor agrees up to a natural
equivalence with the original enriched marked unstraightening. -/
theorem unstraighten_comparison :
    AreHomotopic (covariant B ≫ unstraightenFunctor B) (realize B) := by
  simpa only [unstraightenFunctor, Category.assoc, Category.id_comp] using
    (rectify B).unit.comp_right (realize B)

def inverseFunctor : Inverse (unstraightenFunctor B) := .choose (unstraighten_equivalence B)

def straightenFunctor : Cocart B ⟶ FunCat B := (inverseFunctor B).map

theorem straighten_equivalence :
    SimplicialMap.IsCategoricalEquivalence (straightenFunctor B) :=
  (inverseFunctor B).equivalence

/-- The unit and counit are equivalences of functors on the entire
quasicategories. -/
theorem straightening_equivalence :
    AreHomotopic (unstraightenFunctor B ≫ straightenFunctor B) (𝟙 (FunCat B)) ∧
    AreHomotopic (straightenFunctor B ≫ unstraightenFunctor B) (𝟙 (Cocart B)) :=
  ⟨(inverseFunctor B).unit, (inverseFunctor B).counit⟩

theorem straighten_comparison :
    AreHomotopic (realize B ≫ straightenFunctor B) (covariant B) := by
  refine ((unstraighten_comparison B).symm.comp_right (straightenFunctor B)).trans ?_
  simpa only [Category.assoc, Category.comp_id] using
    (straightening_equivalence B).1.comp_left (covariant B)

end RSTT.Grothendieck.Straightening
