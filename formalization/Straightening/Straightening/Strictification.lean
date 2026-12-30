import HigherToposTheory.Chapter1.CoherentRealizationOpposite
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter2.JoyalBergnerSmallGeneration
import HigherToposTheory.Chapter3.MarkedCartesianExcellentModel
import HigherToposTheory.Chapter3.MarkedDiagramSimplicialModel
import HigherToposTheory.Chapter4.CatInfinityMarkedModel
import HigherToposTheory.Chapter4.StrictEnrichedSupportedChunkCover
import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse

/-!
# Strictification of marked presheaves

For a simplicial set S in universe u the index is the enriched opposite
of its actual coherent realization. Apply the whole-ambient correction
of HTT 4.2.4.4 and compare the sharp model nerve to the ordinary
Cat∞ of u-small quasicategories in universe u+1.
-/

open CategoryTheory MonoidalCategory MonoidalClosed HomotopicalAlgebra
  MorphismProperty SSet HigherToposTheory
open HigherToposTheory.StrictSimplicialDiagrams HigherToposTheory.NativeCoherentOpposite
open HigherToposTheory.JoyalBergner
open scoped Simplicial

noncomputable section

universe u

namespace RSTT.Grothendieck.Straightening.Strictification

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory MarkedSSet.sharpOrdinaryEnrichment
attribute [local instance] uliftEnrichment

/-- A single absolute model used on both sides of the nerve comparison. -/
structure Ambient where
  model : ModelCategory MarkedSSet.{u}
  generators : MorphismProperty MarkedSSet.{u}
  small : IsSmall.{u} generators
  cof : letI := model
    cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations
  weak : letI := model
    weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences
  fib : letI := model
    fibrations MarkedSSet.{u} = (MarkedSSet.cofibrations ⊓ MarkedSSet.absoluteCartesianEquivalences).rlp
  fibrant : letI := model
    ∀ X : MarkedSSet.{u}, IsFibrant X ↔ X.obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ X.obj,
        e ∈ X.marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct
  rlp : letI := model
    generators.rlp = fibrations MarkedSSet.{u}

def ambient : Ambient.{u} := Classical.choice (by
  obtain ⟨M, hC, hW, hF, hA, G, hSmall, hG⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
  exact ⟨⟨M, G, hSmall, hC, hW, hF, hA, hG⟩⟩)

@[instance_reducible] def absoluteModel : ModelCategory MarkedSSet.{u} := ambient.model
attribute [local instance] absoluteModel
local instance : IsLocallyPresentable.{u} MarkedSSet.{u} := by
  obtain ⟨_, _, h, _⟩ := CatInfinityMarkedModel.exists_absoluteModelNerveIso.{u}
  exact h
local instance : IsSmall.{u} ambient.{u}.generators := ambient.small
local instance : IsSmall.{u} MarkedSSet.cofibrationGenerators.{u} :=
  MarkedCartesianExcellentModel.isSmall_cofibrationGenerators

theorem generators_rlp : MarkedSSet.cofibrationGenerators.rlp = trivialFibrations MarkedSSet.{u} := by
  rw [← rlp_weakSaturation.{u}, MarkedSSet.weakSaturation_cofibrationGenerators,
    ← ambient.cof, cofibrations_rlp]

/-- The projective structure at the enriched opposite, using the sharp tensor. -/
def projective (B : SmallSimplicialCategory.{u}) :
    ProjectiveModel (O B) MarkedSSet.sharpEnrichedTensors :=
  projectiveModel (O B) MarkedSSet.sharpEnrichedTensors MarkedSSet.sharpEnrichedCotensors
    (MarkedSSet.sharpEnrichedTensors_isModelCompatible ambient.cof ambient.weak)
    MarkedSSet.cofibrationGenerators ambient.generators generators_rlp ambient.rlp

abbrev Strict (B : SmallSimplicialCategory.{u}) :=
  letI := (projective B).model
  (bifibrantDiagrams (O B) (⊤ : ObjectProperty MarkedSSet.{u})).FullSubcategory

abbrev Values := (bifibrantObjects (⊤ : ObjectProperty MarkedSSet.{u})).FullSubcategory

section ChangeUniverse

variable {A : Type (u+1)} [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

local notation "M" => (bifibrantObjects (⊤ : ObjectProperty A)).FullSubcategory

def toLift : EnrichedFunctor SSet.{u} M (ULift.{u} (BifibrantObject A)) where
  obj X := ⟨⟨X.obj, X.property.2⟩⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp X Y Z := by
    change eComp SSet.{u} _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} _ _ _
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]

def fromLift : EnrichedFunctor SSet.{u} (ULift.{u} (BifibrantObject A)) M where
  obj X := ⟨X.down.obj, trivial, X.down.property⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp X Y Z := by
    change eComp SSet.{u} _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} _ _ _
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]

def liftIso : enrichedNerve M ≅
    enrichedNerve (ULift.{u} (BifibrantObject A)) where
  hom :=
    { app _ := ↾fun σ ↦ σ.comp SSet.{u} toLift
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ EnrichedFunctor.comp_assoc _ _ _ }
  inv :=
    { app _ := ↾fun σ ↦ σ.comp SSet.{u} fromLift
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ EnrichedFunctor.comp_assoc _ _ _ }
  hom_inv_id := by
    ext d σ
    exact EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by simp [EnrichedFunctor.comp, toLift, fromLift])
  inv_hom_id := by
    ext d σ
    exact EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by simp [EnrichedFunctor.comp, toLift, fromLift])

def commonIso : enrichedNerve M ≅
    simplicialNerveFunctor.obj (bifibrantSimplicialCategory.{u,u+1,u,0} A) :=
  liftIso ≪≫ (simplicialNerveEnrichmentULiftIso.{u,u+1}
    (ForgetEnrichment SSet.{u} (ULift.{u} (BifibrantObject A)))).symm

end ChangeUniverse

def catNerve : SSet.{u+1} := enrichedNerve.{u,u+1} Values.{u}

abbrev ValuesLarge :=
  bifibrantSimplicialCategory.{u,u+1,u,0} MarkedSSet.{u}

/-- Expose the individual hom, unit and composition fields before comparing
the transported and explicit sharp enrichments. -/
@[instance_reducible] private def expand (A : Type (u+1)) [E : EnrichedCategory SSet.{u} A] :
    EnrichedCategory SSet.{u} A where
  Hom X Y := X ⟶[SSet.{u}] Y
  id X := eId SSet.{u} X
  comp X Y Z := eComp SSet.{u} X Y Z
  id_comp := E.id_comp
  comp_id := E.comp_id
  assoc := E.assoc

private theorem expand_eq (A : Type (u+1)) [E : EnrichedCategory SSet.{u} A] : E = expand A := rfl

theorem sharp_eq : expand MarkedSSet.SharpEnrichment.{u} =
    MarkedSSet.sharpEnrichment.{u} := by rfl

theorem common_eq : CatInfinityMarkedModel.simplicialModel.{u} =
    bifibrantSimplicialCategory.{u,u+1,u,0} MarkedSSet.{u} :=
  congrArg (fun e : EnrichedCategory SSet.{u} MarkedSSet.{u} =>
    @bifibrantSimplicialCategory.{u,u+1,u,0} MarkedSSet.{u} _ ambient.model e)
      ((expand_eq MarkedSSet.SharpEnrichment.{u}).trans sharp_eq)

def changeModel : CatInfinityMarkedModel.simplicialModel.{u} ≅ ValuesLarge.{u} :=
  eqToIso common_eq

def catToCommon : catInfinity.{u} ≅ simplicialNerveFunctor.obj ValuesLarge.{u} :=
  CatInfinityMarkedModel.nerveIso ambient.cof ambient.fibrant ≪≫
    simplicialNerveFunctor.mapIso changeModel

/-- No enlargement of the value categories occurs here. The comparison
lifts the simplices of their mapping spaces. -/
def valueIso : catNerve.{u} ≅ catInfinity.{u} := by
  let i := commonIso (A := MarkedSSet.{u})
  let j := catToCommon.{u}
  exact i ≪≫ j.symm

variable (S : SSet.{u})

def restriction : enrichedNerve.{u,u+1} (Strict (coherentRealization.obj S)) ⟶
    functorSimplicialSet (SSet.uliftFunctor.{u+1,u}.obj S.op) (enrichedNerve.{u,u+1} Values.{u}) :=
  projectiveBifibrantRestriction (O (coherentRealization.obj S)) MarkedSSet.sharpEnrichedTensors
    MarkedSSet.sharpEnrichedCotensors (projective _) ⊤ (coherentRealizationOpIso.app S).hom

theorem restriction_equivalence : SimplicialMap.IsCategoricalEquivalence (restriction S) := by
  obtain ⟨M, -, hC, hW, -⟩ := exists_bergnerModelCategory_quillenEquivalence.{u}
  let := M
  refine projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient
    (O (coherentRealization.obj S)) MarkedSSet.sharpEnrichedTensors MarkedSSet.sharpEnrichedCotensors
    (MarkedSSet.sharpEnrichedTensors_isModelCompatible ambient.cof ambient.weak)
    (projective _) MarkedSSet.cofibrationGenerators ambient.generators generators_rlp ambient.rlp
    hC hW (coherentRealizationOpIso.app S).hom ?_
  rw [← hW]
  exact (weakEquivalences _).of_isIso _

/-- The literal strictification map followed by the Cat∞ comparison. -/
def classify : enrichedNerve.{u,u+1} (Strict (coherentRealization.obj S)) ⟶
    functorSimplicialSet (SSet.uliftFunctor.{u+1,u}.obj S.op) catInfinity.{u} :=
  restriction S ≫ (ihom _).map valueIso.hom

theorem classify_equivalence : SimplicialMap.IsCategoricalEquivalence (classify S) :=
  (restriction_equivalence S).comp (SimplicialMap.IsCategoricalEquivalence.of_isIso _)

end RSTT.Grothendieck.Straightening.Strictification
