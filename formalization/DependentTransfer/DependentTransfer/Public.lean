import DependentTransfer.Comparison

namespace RSTT.Simplicial.Split.External.DepTransfer
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open Segal.Yoneda
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

open CategoryTheory Limits YonedaArrowComparison HigherToposTheory
open scoped _root_.Simplicial
variable {E Z : BisimplicialSet.{u}}
  (hz : IsReedyFibrant Z) (a : Vertex Z) {p : E ⟶ arrows Z a} (hp : IsReedyLeftFibration p)
include hz hp

/-- The curried statement, transported to the same actual map. -/
theorem curriedWeak : simplicialGeometricWeakEquivalences (evaluation a p) :=
  alongWeakBy Curried.along hz a (arrowBase hz a) hp (𝟙 _)

theorem curriedYoneda : (MorphismProperty.monomorphisms SSet).rlp (evaluation a p) := by
  let _ := RelativeYoneda.point_fibration hp.1 (𝟙 _) (constantArrowPoint Z a)
  exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).mpr
    (curriedWeak hz a hp)

abbrev source (a : Vertex Z) (p : E ⟶ arrows Z a) := verticalSliceMappingSpace p (𝟙 _)
abbrev values (a : Vertex Z) (p : E ⟶ arrows Z a) :=
  pullback (p.app (Opposite.op ⦋0⦌)) (verticalPoint (constantArrowPoint Z a ≫ 𝟙 _))

theorem extend {K L : SSet.{u}} (i : K ⟶ L) [Mono i] (f : K ⟶ source a p)
    (x : L ⟶ values a p) (e : f ≫ evaluation a p = i ≫ x) :
    ∃ g : L ⟶ source a p, i ≫ g = f ∧ g ≫ evaluation a p = x :=
  RelativeYoneda.extend (curriedYoneda hz a hp) i f x e

theorem section_exists : ∃ s : values a p ⟶ source a p, s ≫ evaluation a p = 𝟙 _ :=
  RelativeYoneda.sectionOf (yoneda hz a hp)

end
end RSTT.Simplicial.Split.External.DepTransfer
