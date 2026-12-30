import SpaceBridge.Transport
import HigherToposTheory.Chapter4.PointedEvaluationTriangles

/-! The action of the comparison functor on right mapping spaces. -/

open CategoryTheory Limits Opposite SSet MorphismProperty
open LeanFormalizations.Quasicategories LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial
open HigherToposTheory

namespace RSTT.Simplicial.SpaceBridge
open Transfer Transfer.Reedy DirectedUniverse
universe u v
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

open MonoidalCategory
namespace Transport
variable {K : SSet.{u+1}} {a : K ⊗ Δ[1] ⟶ codes.{u}} {x : K ⟶ elements.{u}}

abbrev points := simplicialUndercategory onePointSpaceVertex.{u}

def decodePoints : elements.{u} ⟶ points.{u} :=
  (Classical.choose genericFamilyComparison).left ≫ pullback.fst _ _

theorem decode_over : decodePoints.{u} ≫ pointedSpacesProjection = family ≫ decodeSpaces := by
  unfold decodePoints
  rw [Category.assoc,pullback.condition,← Category.assoc]
  exact congrArg (fun f => f ≫ decodeSpaces) (Over.w (Classical.choose genericFamilyComparison))

variable {y : spaces.{u} _⦋0⦌} (b : K ⟶ pointOvercategoryTotal pointedSpacesProjection y)

abbrev cone := ((b ≫ pullback.fst _ _) ▷ Δ[1]) ≫ pointOvercategoryArrowPrism y
abbrev initialPoint := b ≫ pullback.snd _ _

theorem starts : SSet.ι₀ ≫ cone b = initialPoint b ≫ pointedSpacesProjection := by
  change b ≫ pullback.fst _ _ ≫ SSet.ι₀ ≫ pointOvercategoryArrowPrism y = _
  rw [pointOvercategoryArrowPrism_zero,pullback.condition]
  rfl

/-- Compatibility with HCFP's actual uncurried evaluation, over any
family of arrows in the overcategory. The homotopy lives in the fiber. -/
theorem evaluate (p : Probe a x)
    (ha : a ≫ decodeSpaces = cone b) (hx : x ≫ decodePoints = initialPoint b) :
    ∃ e, e ≫ pullback.snd (SSet.const y : Δ[0] ⟶ _) pointedSpacesProjection =
      p.act ≫ decodePoints ∧ Nonempty (SSet.Homotopy (b ≫ pointedMappingYonedaAdjoint y) e) := by
  let f : PointOvercategoryPrismLift b := {
    arrow := p.path ≫ decodePoints
    over := by rw [Category.assoc,decode_over,← Category.assoc,p.over]; exact ha
    source := by rw [← Category.assoc,p.source]; exact hx }
  exact ⟨f.endpoint, f.endpoint_snd.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (fun g => g ≫ decodePoints) p.target)),
    pointedMappingYonedaAdjoint_homotopic_transport f⟩

theorem encoded : Nonempty (Probe (cone b ≫ encodeSpaces) (initialPoint b ≫ encodePoints)) := by
  apply probe
  rw [Category.assoc,encode_pullback.w,← Category.assoc,← starts,Category.assoc]

/-- With the strict encoding every HCFP family has the required input.
The result identifies evaluation on all simplices at once. -/
theorem evaluation (p : Probe (cone b ≫ encodeSpaces) (initialPoint b ≫ encodePoints)) :
    ∃ e, e ≫ pullback.snd (SSet.const y : Δ[0] ⟶ _) pointedSpacesProjection ≫ encodePoints =
      p.act ∧ Nonempty (SSet.Homotopy (b ≫ pointedMappingYonedaAdjoint y) e) := by
  let g := encode_pullback.lift p.path (cone b) p.over
  have h : g ≫ encodePoints = p.path := encode_pullback.lift_fst _ _ _
  let f : PointOvercategoryPrismLift b := {
    arrow := g
    over := encode_pullback.lift_snd _ _ _
    source := by
      apply encode_pullback.hom_ext
      · rw [Category.assoc,h,p.source]
      · rw [Category.assoc,show g ≫ pointedSpacesProjection = cone b from
          encode_pullback.lift_snd _ _ _, starts] }
  refine ⟨f.endpoint,?_,pointedMappingYonedaAdjoint_homotopic_transport f⟩
  rw [← Category.assoc,f.endpoint_snd,Category.assoc]
  exact (congrArg (fun t => SSet.ι₁ ≫ t) h).trans p.target

end Transport

theorem fullyFaithful {A B : SSet.{v}} {f : A ⟶ B}
    (e : categoricalEquivalences f) : SimplicialMap.IsFullyFaithful f :=
  ((SimplicialFunctor.isGeometricEquivalence_iff _).mp
    ((SimplicialMap.isCategoricalEquivalence_iff_simplicial f).mp
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).mpr e))).1

theorem mapping (a b : codes.{u} _⦋0⦌) :
    HasSimplicialHomotopyInverse (HigherToposTheory.rightMappingSpaceMap decodeSpaces a b) := by
  let : codes.{u}.Quasicategory := IsSegalSpace.quasicategory_rowZero Completeness.css.1
  exact (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).mp
    (fullyFaithful spacesEquivalence) a b

open MonoidalCategory

abbrev rightPart {A K : SSet.{v}} {c d : A _⦋0⦌}
    (w : K ⟶ HigherToposTheory.rightMappingSpace c d) :=
  w ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const d : Δ[0] ⟶ _))
    (SSet.const c : Δ[0] ⟶ _)

theorem prism_map {A B : SSet.{v}} (f : A ⟶ B) (c d : A _⦋0⦌) :
    (rightPart (HigherToposTheory.rightMappingSpaceMap f c d) ▷ Δ[1]) ≫
      pointOvercategoryArrowPrism (f.app _ d) =
    (rightPart (𝟙 (HigherToposTheory.rightMappingSpace c d)) ▷ Δ[1]) ≫
      pointOvercategoryArrowPrism d ≫ f := by
  rw [← Category.assoc,pointOvercategoryArrowPrism_probe,pointOvercategoryArrowPrism_probe]
  have h := (HigherToposTheory.rightMappingSpaceHomEquiv _ (f.app _ c) (f.app _ d)).apply_symm_apply
    (⟨(HigherToposTheory.rightMappingSpaceHomEquiv _ c d (𝟙 _)).val ≫ f,by
      simp only [← Category.assoc, (HigherToposTheory.rightMappingSpaceHomEquiv _ c d (𝟙 _)).property.1,
        (HigherToposTheory.rightMappingSpaceHomEquiv _ c d (𝟙 _)).property.2,SSet.const_comp,and_self]⟩)
  simp only [Category.assoc]
  congr 1
  congr 1
  exact congrArg Subtype.val h

section
open Transport
variable {K : SSet.{u+1}} {c d : codes.{u} _⦋0⦌}
  (w : K ⟶ HigherToposTheory.rightMappingSpace c d)
  (x : K ⟶ elements.{u}) (hx : x ≫ family = SSet.const c)

abbrev runArrow := (w ▷ Δ[1]) ≫
  (rightPart (𝟙 (HigherToposTheory.rightMappingSpace c d)) ▷ Δ[1]) ≫ pointOvercategoryArrowPrism d

include hx in
theorem runs : Nonempty (Probe (runArrow w) x) := by
  apply probe
  rw [hx]
  change SSet.const c = w ≫ rightPart (𝟙 _) ≫ SSet.ι₀ ≫ pointOvercategoryArrowPrism d
  rw [pointOvercategoryArrowPrism_zero,rightPart,Category.id_comp,pullback.condition]
  simp

def induced :=
  w ≫ HigherToposTheory.rightMappingSpaceMap decodeSpaces c d

include hx in
theorem inducedEvaluation (p : Probe (runArrow w) x) :
    ∃ (b : K ⟶ pointOvercategoryTotal pointedSpacesProjection (decodeSpaces.app _ d)),
      b ≫ pullback.fst _ _ = rightPart (induced w) ∧ initialPoint b = x ≫ decodePoints ∧
      ∃ e, e ≫ pullback.snd (SSet.const (decodeSpaces.app _ d) : Δ[0] ⟶ _) pointedSpacesProjection =
        p.act ≫ decodePoints ∧ Nonempty (SSet.Homotopy (b ≫ pointedMappingYonedaAdjoint _) e) := by
  have h : rightPart (induced w) ≫ simplicialOvercategoryProjection _ =
      (x ≫ decodePoints) ≫ pointedSpacesProjection := by
    rw [rightPart,Category.assoc,pullback.condition,Category.assoc,decode_over,← Category.assoc x,hx]
    simp
  let b := pullback.lift _ _ h
  have e : b ≫ pullback.fst _ _ = rightPart (induced w) := pullback.lift_fst _ _ _
  have t : initialPoint b = x ≫ decodePoints := pullback.lift_snd _ _ _
  refine ⟨b,e,t,evaluate b p ?_ t.symm⟩
  have r : rightPart (induced w) = w ≫ rightPart (HigherToposTheory.rightMappingSpaceMap decodeSpaces c d) :=
    Category.assoc _ _ _
  rw [cone,e,r,comp_whiskerRight]
  simp only [runArrow,Category.assoc,prism_map]
end

end
end RSTT.Simplicial.SpaceBridge
