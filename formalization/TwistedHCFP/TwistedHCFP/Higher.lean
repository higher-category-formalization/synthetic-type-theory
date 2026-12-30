import TwistedHCFP.Embedding
import HigherProbe

/-! Test the induced map on a directed example with arbitrary mapping space. -/
open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra
open LeanFormalizations.CompleteSegalSpaces LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial
namespace RSTT.TwistedTransfer
open YonedaBridge
open Simplicial.SpaceBridge Simplicial.Split Simplicial.Split.Representable
open MonoidalClosed
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500

namespace Examples
open RSTT.HigherProbe

/-- The image has the prescribed mapping space, with no arrows in reverse. -/
theorem forward (K : SSet.{u}) [K.KanComplex] :
    let F := TwistedTransfer.yoneda (HigherProbe.A K)
    W (sendTo K F) ∧ IsEmpty (SSet.Edge (F.app _ (largeTgt K)) (F.app _ (largeSrc K))) := by
  let : ((ihom (U.obj (HigherProbe.A K).op)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have h := TwistedTransfer.fullyFaithful (HigherProbe.A K)
  exact ⟨sendTo_weak K h, noReverse_image K h⟩

/-- The complete loop group of a specified arrow in the image. -/
def loops (G : Type u) [_root_.Group G] :
    G ≃* End (HigherProbe.Group.imagePoint G
      (TwistedTransfer.yoneda (HigherProbe.Group.shape G))) := by
  let : ((ihom (U.obj (HigherProbe.Group.shape G).op)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  exact HigherProbe.Group.imageLoops G (TwistedTransfer.fullyFaithful (HigherProbe.Group.shape G))

/-- Apply the actual map to a nonidentity loop of order two. -/
theorem orderTwo :
    let g := (SSet.mapHomotopyCategory (HigherToposTheory.rightMappingSpaceMap
      (TwistedTransfer.yoneda exampleShape) HigherProbe.left HigherProbe.right)).map generator
    g ≠ 𝟙 _ ∧ g ≫ g = 𝟙 _ := by
  let : ((ihom (U.obj exampleShape.op)).obj spaces.{0}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  exact orderTwo_image (TwistedTransfer.fullyFaithful exampleShape)

end Examples

end
end RSTT.TwistedTransfer
