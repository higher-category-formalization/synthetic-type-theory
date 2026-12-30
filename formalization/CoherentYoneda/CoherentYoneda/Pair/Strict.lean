import CoherentYoneda.Pair.Printed

/-!
# Direct variance through the strict representables on the original index

Here only universe lift is applied to the CSS mapping spaces. Strict
sections compare to the classifier by actual postcomposition, independently
of the choice of inverse to the evaluation in the RSTT transfer.
-/

open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open HomotopicalAlgebra LeanFormalizations.CompleteSegalSpaces
open HigherToposTheory HigherToposTheory.WeakExponentialLimit.Dugger
open scoped Simplicial SSet.modelCategoryQuillen

namespace RSTT.YonedaBridge
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
variable {X Y Z : BisimplicialSet.{u}}

open LeanFormalizations.Quasicategories
open RSTT.Simplicial.Split.Representable

namespace Strict
open LeanFormalizations

private theorem rightIdentity {B : SSet.{u}} (f : B ⟶ B) (h : f = 𝟙 B)
    (x y : B _⦋0⦌) :
    Quasicategories.rightMappingSpaceMap f x y = eqToHom
      (show Quasicategories.rightMappingSpace x y =
        Quasicategories.rightMappingSpace (f.app _ x) (f.app _ y) by rw [h]; rfl) := by
  subst f
  rw [rightMappingSpaceMap_id, eqToHom_refl]

def twice {B : SSet.{u}} (x y : B _⦋0⦌) :
    Quasicategories.rightMappingSpace x y ≅
      Quasicategories.rightMappingSpace (X := B.op.op) (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm x))
        (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm y)) :=
  let e := SSet.opFunctorCompOpFunctorIso.app B
  { hom := Quasicategories.rightMappingSpaceMap e.inv x y
    inv := Quasicategories.rightMappingSpaceMap e.hom (e.inv.app _ x) (e.inv.app _ y)
    hom_inv_id := by
      rw [← rightMappingSpaceMap_comp]
      exact rightIdentity _ e.inv_hom_id _ _
    inv_hom_id := by
      exact (rightMappingSpaceMap_comp e.hom e.inv _ _).symm.trans (rightIdentity _ e.hom_inv_id _ _) }

variable {A : SSet.{u}} (x y : A _⦋0⦌)

abbrev left := leftMappingSpace (printedYonedaEvaluationVertex y) (printedYonedaEvaluationVertex x)

def leftIso : (Printed.domain x y).op ≅ left x y :=
  SSet.opFunctor.mapIso (HigherToposTheory.rightMappingSpaceIso _ _ ≪≫ twice _ _ ≪≫
    (leftMappingSpaceOpIso (printedYonedaEvaluationVertex y) (printedYonedaEvaluationVertex x)).symm) ≪≫
    SSet.opFunctorCompOpFunctorIso.app _

abbrev fiber := pullback (printedYonedaStrictProjection y)
  (SSet.const (printedYonedaEvaluationVertex x) : (Δ[0] : SSet.{u+1}) ⟶ _)

def fiberIso : fiber x y ≅ left x y :=
  let v := printedYonedaEvaluationVertex x
  let p := (SSet.const (printedYonedaEvaluationVertex y) : (Δ[0] : SSet.{u+1}) ⟶ U.obj A.op)
  let q := (SSet.const v : (Δ[0] : SSet.{u+1}) ⟶ U.obj A.op)
  asIso (pullback.map (printedYonedaStrictProjection y) q (joinExtensionsProjection p) q
    (simplicialUndercategoryIsoShared p).hom (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id,simplicialUndercategoryIsoShared_projection])
    (by rw [Category.id_comp,Category.comp_id]))

abbrev transformations := sectionSpace (printedYonedaStrictProjection y) (printedYonedaStrictProjection x)

variable [A.Quasicategory]

def ev : toKanHomotopyCategory.obj (transformations x y) ≅ toKanHomotopyCategory.obj (fiber x y) :=
  invert _ (geometric_of_rlp (rlp_monomorphisms_printedYonedaStrictSectionEvaluation x y))

def target : toKanHomotopyCategory.obj (transformations x y) ≅
    toKanHomotopyCategory.obj (Printed.codomain x y) :=
  invert _ (printedYonedaStrictSectionsToClassifier_geometric x y) ≪≫
    (invert _ (printedYonedaRightMappingToSections_geometric x y)).symm

def source : toKanHomotopyCategory.obj (fiber x y) ≅ toKanHomotopyCategory.obj (Printed.domain x y) :=
  invert _ (printedYonedaStrictTargetFiberComparison_geometric x y) ≪≫ (Printed.value x y).symm

theorem square :
    (target x y).hom =
      (ev x y).hom ≫ (source x y).hom ≫ toKanHomotopyCategory.map (Printed.induced x y) := by
  apply (cancel_mono (Printed.classify x y).hom).mp
  rw [Category.assoc,Category.assoc,← Printed.value_eq]
  simp only [target,source,Printed.classify,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]
  exact (toKanHomotopyCategory.map_comp _ _).symm.trans
    ((congrArg toKanHomotopyCategory.map
      (printedYonedaStrictSectionEvaluation_comparison x y)).trans
        (toKanHomotopyCategory.map_comp _ _))

/-- A direct identification of the left mapping space in the original
universe with the fiber of the larger strict representable. -/
def original {B : SSet.{u}} (x y : B _⦋0⦌) :
    U.obj (leftMappingSpace y x) ≅
      fiber (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm y) :=
  (SSet.opFunctorCompOpFunctorIso.app _).symm ≪≫
    SSet.opFunctor.mapIso (align x y) ≪≫ leftIso _ _ ≪≫ (fiberIso _ _).symm

end Strict

namespace Pair

abbrev big := U.{u} ⋙ toKanHomotopyCategory

variable (a b : Vertex X) (hx : IsCompleteSegalSpaceSpec X)

def largeFiber : big.obj (edges a b) ≅
    toKanHomotopyCategory.obj (Strict.fiber (opVertex a) (opVertex b)) :=
  invert _ ((simplicialGeometricWeakEquivalences_ulift_iff _).mpr (fromOrdered_weak a b hx.1)) ≪≫
    (invert _ ((simplicialGeometricWeakEquivalences_ulift_iff _).mpr (fromLeft_weak a b hx.1))).symm ≪≫
    toKanHomotopyCategory.mapIso (Strict.original (B := Q X) (source a) (source b))

def largeSections : big.obj (maps a b) ≅
    toKanHomotopyCategory.obj (Strict.transformations (opVertex a) (opVertex b)) :=
  let : (Q X).op.Quasicategory := opCategory hx
  invert _ ((simplicialGeometricWeakEquivalences_ulift_iff _).mpr (geometric_of_rlp (trivial a b hx))) ≪≫
    largeFiber a b hx ≪≫ (Strict.ev (opVertex a) (opVertex b)).symm

/-- Direct variance, using the actual strict representables in the printed theorem. -/
theorem strictEmbedding (s : edges a b ⟶ maps a b) (hs : s ≫ evaluation a b = 𝟙 _) :
    letI : (Q X).op.Quasicategory := opCategory hx
    big.map s ≫ (largeSections a b hx).hom ≫ (Strict.target (opVertex a) (opVertex b)).hom =
    (largeFiber a b hx).hom ≫ (Strict.source (opVertex a) (opVertex b)).hom ≫
      toKanHomotopyCategory.map (Printed.induced (opVertex a) (opVertex b)) := by
  let : (Q X).op.Quasicategory := opCategory hx
  rw [Strict.square]
  simp only [largeSections,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc]
  change big.map s ≫ big.map (evaluation a b) ≫ _ = _
  rw [← Functor.map_comp_assoc,hs,CategoryTheory.Functor.map_id,Category.id_comp]

end Pair
end
end RSTT.YonedaBridge
