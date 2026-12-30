import DiagramTransport.Source
import DiagramTransport.Input

/-! Two lifts over one prism. The comparison is a homotopy of maps of
simplicial sets, prior to passage to the homotopy category. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.Simplicial.DiagramTransport
open SpaceBridge Transfer Transfer.Reedy DirectedUniverse
open Transfer.Double Families Split
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
open SpaceBridge.Transport
namespace Real
open MonoidalClosed
variable {B : SSet.{u+1}} (a b : Hom (context B) Spaces.{u})
  (F G : B ⟶ spaces.{u}) (ha : row a = F ≫ encodeSpaces) (hb : row b = G ≫ encodeSpaces)

abbrev d := diagramRightMappingPrismLift pointedSpacesProjection F G
  leftFibrations_pointedSpacesProjection
abbrev action := diagramRightMappingToSections pointedSpacesProjection F G
  leftFibrations_pointedSpacesProjection

def other (ha : row a = F ≫ encodeSpaces) :=
  (((sourceIso a F ha).hom ▷ diagramRightMappingSpace F G) ▷ Δ[1]) ≫
    (α_ _ _ _).hom ≫ MonoidalClosed.uncurry (d F G) ≫ encodePoints

include ha in
theorem other_zero : SSet.ι₀ ≫ other a F G ha =
    CartesianMonoidalCategory.fst _ _ ≫ point a := by
  rw [other,SSet.ι₀_comp_assoc]
  change _ ≫ pullback pointedSpacesProjection F ◁ SSet.ι₀ ≫
    MonoidalClosed.uncurry (d F G) ≫ encodePoints = _
  rw [← Category.assoc (_ ◁ _),← uncurry_natural_left,d,diagramRightMappingPrismLift_initial]
  have e := uncurry_functionSpaceDiagramPoint (pullback.fst pointedSpacesProjection F)
    (diagramRightMappingSpace F G)
  simp only [functionSpaceDiagramPoint,SSet.yonedaEquiv_symm_zero,SSet.comp_const] at e
  rw [e,Category.assoc,CartesianMonoidalCategory.whiskerRight_fst_assoc,input_point]

include ha hb in
theorem other_one : SSet.ι₁ ≫ other a F G ha =
    Sections.run (action F G ≫ (out a b F G ha hb).hom) := by
  rw [other,SSet.ι₁_comp_assoc,out_run]
  have e := diagramRightMappingToSections_family pointedSpacesProjection F G
    leftFibrations_pointedSpacesProjection (𝟙 _)
  simp only [Category.id_comp,whiskerLeft_id] at e
  rw [Sections.run,action,e,uncurry_natural_left]
  rfl

include ha hb in
theorem other_over : other a F G ha ≫ family =
    runPath a b (base a b F G ha hb) ≫ family := by
  rw [run_over,base_path,Cyl.eval,other,Category.assoc,Category.assoc,Category.assoc,
    encode_pullback.w,← Category.assoc (MonoidalClosed.uncurry _),
    ← uncurry_natural_right,d,prism_over,uncurry_pre_app]
  rw [← input_drop a F ha]
  rfl

include ha hb in
theorem comparison : Nonempty (SSet.Homotopy
    (action F G ≫ (out a b F G ha hb).hom)
    (base a b F G ha hb ≫ motion a b)) :=
  same_action family_left (other_over a b F G ha hb)
    ((other_zero a F G ha).trans (run_zero a b _).symm)
    (other_one a b F G ha hb).symm (run_one a b _).symm

end Real

end
end RSTT.Simplicial.DiagramTransport
