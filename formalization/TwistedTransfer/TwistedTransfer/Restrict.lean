import TwistedTransfer.Classifier
import CoherentYoneda.Application

/-! Restriction of the same two-variable comparison to a fixed source. -/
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

variable (A : SSet.{u})

abbrev label := U.map (unpack A) ≫ printedYonedaMap A

/-- The only geometric input requested of the external library. -/
def Classified := LeftFibrationCovariantZigzag (Over.mk (U.map (twisted A))) (spec (label A))

variable {A} [A.Quasicategory]

theorem identify (h : Classified A) :
    AreHomotopic (hom A) (homDiagram A) := by
  have e := comparison A _ h
  rw [input,label,Category.assoc,← Category.assoc (U.map _),← Functor.map_comp,pack_unpack,
    U.map_id,Category.id_comp,printedYonedaMap_eq_mappingSpaceDiagram] at e
  exact e

omit [A.Quasicategory] in
/-- One comparison over the whole pair base, before fixing either point. -/
theorem comparisonOver (h : Classified A) : Rel (familyOver A) (spec (homDiagram A)) := by
  have e := (Rel.of_zigzag h).change (input A)
  have k : input A ≫ label A = homDiagram A := by
    rw [input,label,Category.assoc,← Category.assoc (U.map _),← Functor.map_comp,pack_unpack,
      U.map_id,Category.id_comp,printedYonedaMap_eq_mappingSpaceDiagram]
    rfl
  exact e.trans (Rel.iso (((Over.pullbackComp (input A) (label A)).app
    (Over.mk pointedSpacesProjection)).symm ≪≫ eqToIso (congrArg spec k)))

/-- The fixed source restriction, still stable under arbitrary test diagrams. -/
theorem fixed (h : Classified A) (a : A _⦋0⦌) :
    Rel (Fixed.strict a) ((Over.pullback (Fixed.atObject a)).obj (familyOver A)) := by
  have hl : leftFibrations (familyOver A).hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) (liftLeft (twisted_left A))
  obtain ⟨f,hf⟩ := comparisonOver h
  have hs := spec_left (homDiagram A)
  have hr := Rel.reverse hl hs f ((covariantHEquivalences_iff_geometric_vertexFibres f hl hs).mpr
    fun v => hf v)
  have e : Fixed.actual a ≅ (Over.pullback (Fixed.atObject a)).obj (spec (homDiagram A)) :=
    eqToIso (congrArg spec (Fixed.value a)) ≪≫
      (Over.pullbackComp _ _).app (Over.mk pointedSpacesProjection)
  exact (Rel.trans ⟨Fixed.compare a, Fixed.universal a⟩ (.iso e)).trans (hr.change _)

theorem restrictCSS {X : BisimplicialSet.{u}} (hx : IsCompleteSegalSpaceSpec X)
    (h : Classified (Pair.Q X).op) (a : Vertex X) :
    Rel (Pair.overBase a) ((Over.pullback (Fixed.atObject (Pair.opVertex a))).obj
      (familyOver (Pair.Q X).op)) := by
  let := Pair.opCategory hx
  obtain ⟨i,e⟩ := Slice.css a
  let k : Pair.overBase a ≅ Fixed.strict (Pair.opVertex a) := Over.isoMk i e
  exact (Rel.iso k).trans (fixed h _)

end
end RSTT.TwistedTransfer
