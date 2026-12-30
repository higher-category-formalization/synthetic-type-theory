module

public import HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence
public import LeanFormalizations.Quasicategories.CofinalComposition
public import LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEndpoint
import all LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence

/-!
# The value of a transported Yoneda family

The literal identity and the enriched identity have equal images in
a common cylinder. The resulting comparison is invertible by the two
charts of that cylinder. No cancellation against an evaluation theorem
is used in this calculation.
-/

open CategoryTheory Limits Opposite
open LeanFormalizations.Quasicategories HigherToposTheory
open scoped Simplicial

namespace RSTT.DiagramEndpoint
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 5200

/-- The map induced by the actual embedding, the chosen simultaneous
transport, and evaluation at the strict identity form a weak equivalence. -/
public theorem value {A : SSet.{u}} [A.Quasicategory] (x y : A _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (HigherToposTheory.rightMappingSpaceMap (printedYonedaEmbedding A) (ULift.up x) (ULift.up y) ≫
        printedYonedaRightMappingToSections x y ≫ printedYonedaSectionIdentityEvaluation x y) := by
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  rw [printedYonedaRightMappingToSections_value_comparison]
  exact originalRightMappingValueComparison_isIso x y

/-- Fiberwise equivalences of left fibrations are left cofinal on total
spaces. The factorization takes place over the common base. -/
public theorem cofinal {S : SSet.{u}} {P Q : Over S}
    (i : P ⟶ Q) (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (hv : ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      simplicialGeometricWeakEquivalences ((Over.pullback v).map i).left) :
    IsLeftCofinal i.left := by
  obtain ⟨M, a, p, fac, _, ha, hp⟩ := factors_leftFibration_comparison i hp hq
    (fun v => (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 (hv v))
  rw [← fac, Over.comp_left]
  exact (isLeftCofinal_of_leftAnodyne ha).comp (isLeftCofinal_of_rlp_monomorphisms hp)

end
end RSTT.DiagramEndpoint
