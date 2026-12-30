import CoherentYoneda.Compatibility

/-! Tests with arbitrary diagrams and the category of all small spaces. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

namespace RSTT.YonedaBridge
open Simplicial.SpaceBridge
open Simplicial.Split Simplicial.Split.Representable
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
namespace Pair
variable {X : BisimplicialSet.{u}} (a : Vertex X)

abbrev overBase : Over (U.obj (Q X).op.op) :=
  Over.mk (U.map (rowZero.map (rep a)) ≫ (Slice.base (Q X)).hom)

theorem represents (h : IsCompleteSegalSpaceSpec X) :
    Rel (overBase a) (spec (Fixed.valueAt (opVertex a))) := by
  let := opCategory h
  obtain ⟨i,e⟩ := Slice.css a
  let k : overBase a ≅ Fixed.strict (opVertex a) := Over.isoMk i e
  exact (Rel.iso k).trans (Fixed.realizes _)

/-- A single comparison over the entire target. Restrict to arbitrary
test diagrams with the same map, without making new choices. -/
theorem allTests (h : IsCompleteSegalSpaceSpec X) :
    ∃ f : overBase a ⟶ spec (Fixed.valueAt (opVertex a)),
      ∀ {K : SSet.{u+1}} (k : K ⟶ U.obj (Q X).op.op),
        simplicialGeometricWeakEquivalences ((Over.pullback k).map f).left :=
  represents a h
end Pair

namespace Spaces
open Simplicial.DirectedUniverse Simplicial.Transfer.Reedy

theorem fullyFaithful : SimplicialMap.IsFullyFaithful
    (covariant (obj Spaces.{u})) := covariantFullyFaithful Completeness.css

theorem representable (A : KanCat.{u}) :
    Rel (Pair.overBase (X := obj Spaces) (Simplicial.SpaceBridge.name A))
      (spec (Fixed.valueAt (Pair.opVertex (X := obj Spaces) (Simplicial.SpaceBridge.name A)))) :=
  Pair.represents _ Completeness.css

end Spaces

end
end RSTT.YonedaBridge
