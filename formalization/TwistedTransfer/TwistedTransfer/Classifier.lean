import TwistedTransfer.Horizontal
import CoherentYoneda.Diagram
import LeanFormalizations.Quasicategories.TwistedArrowHorn

/-! Straighten subdivision before comparing with any Yoneda functor. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

namespace RSTT.TwistedTransfer
open Simplicial.SpaceBridge
open Simplicial.Split Simplicial.Split.Representable
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
open YonedaBridge CartesianMonoidalCategory
open SSet

/-- The change of presentation on the row is an isomorphism over the two
endpoints. No equivalence of categories is used in this identification. -/
def rowBase (X : BisimplicialSet.{u}) :
    rowZero.obj (rev (X ⨯ rev X)) ≅ (rowZero.obj X ⨯ (rowZero.obj X).op).op :=
  SSet.opFunctor.mapIso (asIso (Limits.prodComparison rowZero X (rev X)))

theorem row_compare (X : BisimplicialSet.{u}) :
    rowZero.map (projection X) ≫ (rowBase X).hom =
      SSet.opFunctor.map (twistedArrowProjection (rowZero.obj X)) := by
  have e : rowZero.map (ends X) ≫ Limits.prodComparison rowZero X (rev X) =
      twistedArrowProjection (rowZero.obj X) := by
    apply prod.hom_ext
    · rw [Category.assoc, Limits.prodComparison_fst, ← Functor.map_comp, ends, prod.lift_fst]
      exact (twistedArrowProjection_fst _).symm
    · rw [Category.assoc, Limits.prodComparison_snd, ← Functor.map_comp, ends, prod.lift_snd]
      exact (twistedArrowProjection_snd (rowZero.obj X)).symm
  exact (SSet.opFunctor.map_comp _ _).symm.trans (congrArg SSet.opFunctor.map e)

variable (A : SSet.{u})

abbrev twisted := SSet.opFunctor.map (twistedArrowProjection A)
abbrev sourceBase := (A ⨯ A.op).op

theorem twisted_left [A.Quasicategory] : leftFibrations (twisted A) :=
  (rightFibrations_iff_op_leftFibrations _).mp (rightFibrations_twistedArrowProjection A)

/-- Unpack the reversal of the target block and the categorical product. -/
def unpack : sourceBase A ⟶ A.op ⊗ A :=
  CartesianMonoidalCategory.lift (SSet.opFunctor.map (prod.fst : A ⨯ A.op ⟶ A))
    (SSet.opFunctor.map (prod.snd : A ⨯ A.op ⟶ A.op) ≫
      (opFunctorCompOpFunctorIso.app A).hom)

def pack : A.op ⊗ A ⟶ sourceBase A :=
  prod.lift (fst _ _) (snd _ _ ≫ (opFunctorCompOpFunctorIso.app A).inv) ≫
    inv (Limits.prodComparison SSet.opFunctor A A.op)

theorem pack_unpack : pack A ≫ unpack A = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.id_comp, Category.assoc, unpack, CartesianMonoidalCategory.lift_fst,
      ← Limits.prodComparison_fst SSet.opFunctor A A.op]
    simp only [pack,Category.assoc,IsIso.inv_hom_id_assoc]
    exact prod.lift_fst (fst A.op A) (snd A.op A ≫ (opFunctorCompOpFunctorIso.app A).inv)
  · rw [Category.id_comp, Category.assoc, unpack, CartesianMonoidalCategory.lift_snd,
      ← Limits.prodComparison_snd SSet.opFunctor A A.op]
    simp only [pack,Category.assoc,IsIso.inv_hom_id_assoc]
    exact (prod.lift_snd_assoc (fst A.op A) (snd A.op A ≫ (opFunctorCompOpFunctorIso.app A).inv)
      (opFunctorCompOpFunctorIso.app A).hom).trans (by simp)

theorem unpack_pack : unpack A ≫ pack A = 𝟙 _ := by
  apply (cancel_mono (Limits.prodComparison SSet.opFunctor A A.op)).mp
  apply prod.hom_ext <;> simp [pack,unpack]

/-- The lift and change of base required by the external API. -/
abbrev input := Functor.LaxMonoidal.μ U A.op A ≫ U.map (pack A)
abbrev familyOver := (Over.pullback (input A)).obj (Over.mk (U.map (twisted A)))
def straightHom := input A ≫ straight (twisted A)

/-- The actual code in the Reedy classifier, chosen without reference to
the printed Yoneda map. -/
def homCode := Diagram.code (straightHom A)
def hom := homCode A ≫ decodeSpaces

theorem classified [A.Quasicategory] : Rel (familyOver A) (spec (straightHom A)) :=
  ((Rel.of_zigzag (smallLeftFibration_classification _ (twisted_left A))).change
    (input A)).trans (Rel.iso ((Over.pullbackComp (input A) (straight (twisted A))).app (Over.mk pointedSpacesProjection)).symm)

theorem realizes [A.Quasicategory] : Rel (familyOver A) (genericAt (homCode A)) :=
  (classified A).trans (Rel.iso (Diagram.fiberIso _).symm)

theorem comparison [A.Quasicategory] (F : U.obj (sourceBase A) ⟶ spaces.{u})
    (h : LeftFibrationCovariantZigzag (Over.mk (U.map (twisted A))) (spec F)) :
    AreHomotopic (hom A) (input A ≫ F) := by
  have h' := Rel.of_zigzag (Relation.EqvGen.symm _ _
    (smallLeftFibration_classification _ (twisted_left A)))
  exact (Diagram.compare _).trans
    (AreHomotopic.comp_left _ (classifyUnique (h'.trans (Rel.of_zigzag h))))

end
end RSTT.TwistedTransfer
