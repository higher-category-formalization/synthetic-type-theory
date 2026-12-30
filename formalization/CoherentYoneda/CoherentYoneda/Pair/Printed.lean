import CoherentYoneda.Pair.Evaluation
import CoherentYoneda.Pair.Lift
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence

/-!
# The actual map on right mapping spaces of the printed Yoneda embedding

Fix two objects of a complete Segal space. Opposite and ULift are used on
both sides of the transferred evaluation. The comparison of its source
with the presheaf mapping space is made through evaluation at the strict
identity and the enriched cylinder comparison. The resulting triangle
identifies the inverse of the transferred evaluation with the actual
induced map in the Kan homotopy category.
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

namespace Printed

variable {A : SSet.{u}} (x y : A _⦋0⦌)

abbrev domain := HigherToposTheory.rightMappingSpace (C := U.obj A) (ULift.up x) (ULift.up y)
abbrev codomain := HigherToposTheory.rightMappingSpace (printedYonedaVertex x) (printedYonedaVertex y)
abbrev induced : domain x y ⟶ codomain x y :=
  rightMappingSpaceMap (printedYonedaEmbedding A) (ULift.up x) (ULift.up y)

variable [A.Quasicategory]

def classify : toKanHomotopyCategory.obj (codomain x y) ≅
    toKanHomotopyCategory.obj (printedYonedaValueFiber x y) :=
  invert _ (printedYonedaRightMappingToSections_geometric x y) ≪≫
    invert _ (geometric_of_rlp (rlp_monomorphisms_printedYonedaSectionIdentityEvaluation x y))

theorem value_isIso : IsIso (printedYonedaOriginalRightMappingValueComparison x y) := by
  rw [← printedYonedaRightMappingToSections_value_comparison]
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mp
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (printedYonedaRightMappingSpaceMap_geometric A _ _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      (printedYonedaRightMappingToSections_geometric x y)
      (geometric_of_rlp (rlp_monomorphisms_printedYonedaSectionIdentityEvaluation x y)))

def value : toKanHomotopyCategory.obj (domain x y) ≅
    toKanHomotopyCategory.obj (printedYonedaValueFiber x y) :=
  let : IsIso (printedYonedaOriginalRightMappingValueComparison x y) := value_isIso x y
  asIso (printedYonedaOriginalRightMappingValueComparison x y)

theorem value_eq :
    (value x y).hom = toKanHomotopyCategory.map (induced x y) ≫ (classify x y).hom := by
  have h := printedYonedaRightMappingToSections_value_comparison x y
  rw [Functor.map_comp,Functor.map_comp] at h
  exact h.symm

end Printed

namespace Pair

variable (a b : Vertex X)

abbrev opVertex : (Q X).op _⦋0⦌ := SSet.opObjEquiv.symm (source a)
abbrev k := O.{u} ⋙ toKanHomotopyCategory

variable (hx : IsCompleteSegalSpaceSpec X)

/-- Change of input through the diagonal fiber and the two mapping-space presentations. -/
def input : k.obj (edges a b) ≅
    toKanHomotopyCategory.obj (Printed.domain (opVertex a) (opVertex b)) :=
  invert _ (opLift_weak (fromOrdered_weak a b hx.1)) ≪≫
    (invert _ (opLift_weak (fromLeft_weak a b hx.1))).symm ≪≫
    toKanHomotopyCategory.mapIso (align (Q := Q X) (source a) (source b))

def transferred : k.obj (maps a b) ≅ k.obj (edges a b) :=
  invert _ (opLift_weak (geometric_of_rlp (trivial a b hx)))

theorem opCategory (h : IsCompleteSegalSpaceSpec X) : (Q X).op.Quasicategory := by
  let : (Q X).Quasicategory := row_category h
  exact LeanFormalizations.Quasicategories.quasicategory_op

/-- Compare the outputs by evaluating both at their identities. -/
def output : k.obj (maps a b) ≅
    toKanHomotopyCategory.obj (Printed.codomain (opVertex a) (opVertex b)) :=
  let : (Q X).op.Quasicategory := opCategory hx
  transferred a b hx ≪≫ input a b hx ≪≫
    Printed.value (opVertex a) (opVertex b) ≪≫ (Printed.classify (opVertex a) (opVertex b)).symm

/-- Evaluate the output comparison on HCFP's strict representable at its identity. -/
theorem atIdentity :
    (output a b hx).hom ≫
      toKanHomotopyCategory.map (printedYonedaRightMappingToSections (opVertex a) (opVertex b)) ≫
      toKanHomotopyCategory.map (printedYonedaSectionIdentityEvaluation (opVertex a) (opVertex b)) =
    k.map (evaluation a b) ≫ (input a b hx).hom ≫
      printedYonedaOriginalRightMappingValueComparison (opVertex a) (opVertex b) := by
  let : (Q X).op.Quasicategory := opCategory hx
  change (output a b hx).hom ≫ (Printed.classify (opVertex a) (opVertex b)).hom =
    (transferred a b hx).hom ≫ _ ≫ (Printed.value (opVertex a) (opVertex b)).hom
  simp only [output,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id,Category.comp_id]

/-- The printed induced map agrees with the inverse of the transferred Yoneda evaluation. -/
theorem embedding :
    (transferred a b hx).inv ≫ (output a b hx).hom =
      (input a b hx).hom ≫ toKanHomotopyCategory.map (Printed.induced (opVertex a) (opVertex b)) := by
  let : (Q X).op.Quasicategory := opCategory hx
  simp only [output,Iso.trans_hom,Iso.symm_hom,Printed.value_eq,Category.assoc,
    Iso.inv_hom_id_assoc,Iso.hom_inv_id,Category.comp_id]

/-- Any strict right inverse gives the same comparison after localization. -/
theorem anySection (s : edges a b ⟶ maps a b) (hs : s ≫ evaluation a b = 𝟙 _) :
    k.map s ≫ (output a b hx).hom =
      (input a b hx).hom ≫ toKanHomotopyCategory.map (Printed.induced (opVertex a) (opVertex b)) := by
  rw [← embedding]
  have he : k.map s = (transferred a b hx).inv := by
    apply (cancel_mono (transferred a b hx).hom).mp
    rw [Iso.inv_hom_id]
    change k.map _ ≫ k.map _ = _
    rw [← Functor.map_comp,hs,CategoryTheory.Functor.map_id]
  rw [he]

theorem normalized :
    k.map (inverse a b hx) ≫ (output a b hx).hom =
      (input a b hx).hom ≫ toKanHomotopyCategory.map (Printed.induced (opVertex a) (opVertex b)) :=
  anySection a b hx _ (right a b hx)

end Pair
end
end RSTT.YonedaBridge
