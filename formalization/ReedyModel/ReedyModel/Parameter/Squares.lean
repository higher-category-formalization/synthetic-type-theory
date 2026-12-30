import ReedyModel.Parameter.Strict
import ReedyModel.Parameter.MapPaths
import ReedyModel.Parameter.Passage

/-!
# Reading the derived rules over arbitrary Reedy fibrant objects

We evaluate each rule once over a generic input. Ordinary substitution
then computes its value on every generalized element. The two leaves
in each direction have independent proofs, through the projection of
the actual strict extension type.
-/
namespace RSTT.Simplicial.Split.Parameter.Passage
open Transfer Double Families Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open Pasting
noncomputable section
universe u
variable {W V E : Double.{u}} (h : IsReedyFibrant (obj E))

abbrev strictFiber := Strict.filling (constant h) horn₂₁InSimplex
abbrev middle := Strict.all (constant h) horn₂₁InSimplex

def family : Test → TypeOver terminal.{u}
  | .segal => isSegal h
  | .fillers => middle h
  | .restriction => restrictionTest h

set_option maxHeartbeats 105000
set_option maxRecDepth 400

theorem prop (i : Test) : LocalProp (family h i) := by
  cases i
  · exact leftProp h
  · exact LocalProp.pi _ _ (LocalProp.contraction (strictFiber h))
  · exact rightProp h

def shapeSquare (D : Shape (Simplicial.power 2)) :
    Double.Equiv (diagrams (constant h) D).total (Double.power (weight D) E) :=
  ⟨Restriction.value D (Split.forget E) (.id terminal),Restriction.constantInverse D E,
    fun z => Hom.at (Restriction.left_inverse D E) z,fun _ => rfl⟩

def boundary : Comparison (strictFiber h).projection (rs55 E) :=
  (Strict.comparison (constant h) horn₂₁InSimplex).trans
    ⟨shapeSquare h Segal.triangle,shapeSquare h horn₂₁,fun _ => rfl⟩

/-- Change the base of the generic composite to the corresponding horn,
and replace the triangle and its third edge by the underlying filler. -/
def reassemble : Comparison (composites h).projection (strictFiber h).projection :=
  (Pasting.compare h).trans (boundary h).symm

theorem middleAt (g : Hom W terminal.{u}) :
    Nonempty ((middle h).pull g).Value ↔ Triv (tensor (.id W) (strictFiber h).projection) :=
  probesPi (diagrams (constant h) horn₂₁) _ (probesContract (strictFiber h)) (Stages.root g)

theorem alongSpine (g : Hom W terminal.{u}) :
    Nonempty ((isSegal h).pull g).Value ↔ Nonempty ((middle h).pull g).Value :=
  (probes h (Stages.root g)).trans ((rectangleTest _).symm.trans
    ((Stages.compare W (reassemble h)).test.trans ((rectangleTest _).trans (middleAt h g).symm)))

theorem alongProjection (g : Hom W terminal.{u}) :
    Nonempty ((middle h).pull g).Value ↔ Nonempty ((restrictionTest h).pull g).Value :=
  (middleAt h g).trans ((rectangleTest _).symm.trans
    ((Stages.compare W (boundary h)).test.trans ((rectangleTest _).trans (rightAt h g).symm)))

end
end RSTT.Simplicial.Split.Parameter.Passage
