module

public import HigherToposTheory.Chapter5.PrintedPresheafDensity
public import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import all HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences

/-!
# General geometry of the density proof

Keep the geometric helpers of the pinned HCFP density proof behind this
interface. Only two facts are needed. A full subcategory containing x
detects the colimit after pullback to the arrows out of x. A categorical
equivalence over the base induces a cofinal change of the indexing slice.
-/

open CategoryTheory Limits Opposite
open LeanFormalizations.Quasicategories HigherToposTheory
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

namespace RSTT.Density
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 4500

variable {C : SSet.{u}} [C.Quasicategory]

public theorem geometric (P : ObjectProperty C.HomotopyCategory)
    (x : C _⦋0⦌) (hx : P (SSet.HomotopyCategory.mk x)) (y : C _⦋0⦌) :
    let i := (HigherToposTheory.fullSubcategory C P).ι
    let v := (SSet.const (X := Δ[0]) y)
    let p := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)
    simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd p (linkEvaluation i v))
        (simplicialRightConeDiagram.app (relativeLink i v))) := by
  let i := (HigherToposTheory.fullSubcategory C P).ι
  let v := (SSet.const (X := Δ[0]) y)
  let p := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x)
  let q := simplicialOvercategoryProjection v
  let a := pullback.fst q i
  have hp := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))
  have hq := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection v)
  apply geometric_coneRestriction_of_sliceRestriction (y := y) a p hp
  let J : Over.mk (pullback.snd q i ≫ i) ⟶ Over.mk q := Over.homMk a pullback.condition
  let e : Over.mk (a ≫ q) ≅ Over.mk (pullback.snd q i ≫ i) :=
    Over.isoMk (Iso.refl _) ((Category.id_comp _).trans pullback.condition.symm)
  have he : e.hom ≫ J = restrictionToSlice (y := y) a :=
    Over.OverMorphism.ext (Category.id_comp _)
  rw [← he, Functor.map_comp, Over.comp_left,
    simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  exact geometric_fullSubcategory_doubleSlice P ⟨x,(mem_fullSubcategory_obj_zero P x).2 hx⟩ q hq

public theorem restrict_index {A B : SSet.{u}} [B.Quasicategory] {j : A ⟶ C}
    (g : A ⟶ B) (i : B ⟶ C) (w : g ≫ i = j) (hg : SSet.categoricalEquivalences g)
    (y : C _⦋0⦌) (h : IsColimitDiagram (linkEvaluation i (SSet.const (X := Δ[0]) y))) :
    IsColimitDiagram (linkEvaluation j (SSet.const (X := Δ[0]) y)) := by
  have he := categoricalEquivalences_linkPostcomp_over_identity g i w.symm
    hg (SSet.const (X := Δ[0]) y)
  have hc := isCofinal_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he)
  have hr := (isColimitDiagram_restrict_iff hc _).1 h
  rw [linkPostcomp_evaluation, Category.comp_id] at hr
  exact hr


public theorem to_image {A : SSet.{u}} (j : A ⟶ C) (hj : SimplicialMap.IsFullyFaithful j) :
    SSet.categoricalEquivalences (toFullVertexImage j) :=
  (fullVertexImage_equivalence j hj).categoricalEquivalences

end
end RSTT.Density
