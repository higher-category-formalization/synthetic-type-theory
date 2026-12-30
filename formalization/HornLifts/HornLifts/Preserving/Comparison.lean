import HornLifts.Preserving.Embedding
import HornLifts.Preserving.NaturalIso
import Straightening.Equivalence

/-! A strict comparison of coherent nerves, including the actual forgetful map. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u
noncomputable section
namespace RSTT.Grothendieck.HornLifts.Diagrams
open Higher MarkedSSet
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1400
set_option maxHeartbeats 145000

variable {B X Y Z K : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B}

open Straightening
open HomotopicalAlgebra Straightening.Enriched
attribute [local instance] kanQuillenModelCategory sharpSliceOrdinaryEnrichment sliceModel

/-- Comparison with natural markings on the opposite base. -/
def enrichedComparison (B : SSet.{u}) : cocartCategory B ≅ category B.op :=
  (asIso (markFunctor B)).symm ≪≫ asIso (vertical B.op)

theorem comparison_on_families (B : SSet.{u}) :
    markFunctor B ≫ (enrichedComparison B).hom ≫ inclusion B.op = enlarge B.op := by
  rw [enrichedComparison,Iso.trans_hom,Iso.symm_hom,← Category.assoc,← Category.assoc]
  simp only [asIso_inv,asIso_hom,IsIso.hom_inv_id,Category.id_comp,vertical_forget]

def comparison (B : SSet.{u}) : Cocart B ≅ preserving B.op :=
  simplicialNerveFunctor.mapIso (enrichedComparison B)

/-- The map to the ambient marked slice only forgets markings. -/
def toSlice (B : SSet.{u}) : Cocart B ⟶ slice B.op :=
  (comparison B).hom ≫ forgetToSlice B.op

theorem toSlice_geometric (B : SSet.{u}) :
    simplicialNerveFunctor.map (markFunctor B) ≫ toSlice B = geometricMap B.op := by
  change _ ≫ simplicialNerveFunctor.map (enrichedComparison B).hom ≫
    simplicialNerveFunctor.map (inclusion B.op) = _
  rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp,comparison_on_families]

instance toSlice_mono (B : SSet.{u}) : Mono (toSlice B) := by
  unfold toSlice
  infer_instance

/-- Unique strict lifting along the actual marked forgetful map. -/
theorem marked_lift {K : SSet.{u+1}} (f : K ⟶ slice B.op) :
    (∃! g : K ⟶ Cocart B, g ≫ toSlice B = f) ↔ Allowed f :=
  (liftThrough (comparison B) (forgetToSlice B.op) f).trans (diagram_iff f)

def changeMarking (P : Family B.op) : ambient B.op := presentation P.cart

theorem object_eq (P : Family B.op) :
    ((enrichedComparison B).hom.obj (markFamily (B := B) P)).1 =
      changeMarking (B := B) P :=
  congrArg (fun F : families B.op ⟶ ambient B.op => F.obj P) (comparison_on_families B)

theorem on_vertex (p : X ⟶ B) (hp : IsCocartesianFibration p) :
    coherentNerveVertexEquiv _ ((toSlice B).app _ (vertex p hp)) =
      (show ambient B.op from presentation (p := opFunctor.map p) hp) := by
  unfold toSlice
  rw [NatTrans.comp_app,ConcreteCategory.comp_apply]
  rw [comparison]
  change coherentNerveVertexEquiv _ ((simplicialNerveFunctor.map (inclusion B.op)).app _
    ((simplicialNerveFunctor.map (enrichedComparison B).hom).app _ (vertex p hp))) = _
  rw [coherentNerveVertexEquiv_naturality,coherentNerveVertexEquiv_naturality,
    vertex, Equiv.apply_symm_apply]
  exact object_eq (B := B) ⟨_,opFunctor.map p,hp⟩

end RSTT.Grothendieck.HornLifts.Diagrams
