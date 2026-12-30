import ClosedGeometry.Complete
import ClosedGeometry.Pi
import LeanFormalizations.CompleteSegalSpaces.CompleteSegalPullbacks

/-! The two function types of RS 10.9, identified with the external
powers. Only transport along isomorphisms is needed at this step. -/
namespace RSTT.Simplicial.Split.ClosedGeometry
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

open Classified (B root interpretation)
open RSTT.RezkComparison RSTT.RezkComparison.Internal

variable {E : Double.{u}} (w : IsReedyFibrant (obj E))
  {A : Ty sig 0 0} (t : IsType B .nil A)

theorem arrowCode :
    interpretation w (t.arr Classified.baseForm) =
      (interpretation w t).pi ((Classified.objects w).pull (interpretation w t).projection) :=
  (closedName w _).agree (.pi (closedName w t)
    ((Classified.nameX w).shift WF.nil _)) WF.nil (t.arr Classified.baseForm)

theorem shapeCode {I : Cube sig} (K : Shape I) :
    interpretation w (Diagram.form K Classified.baseForm) =
      FreeSegal.diagram (Classified.objects w) K :=
  (closedName w _).agree (FreeSegal.nameDiagram WF.nil (Classified.nameX w) K)
    WF.nil (Diagram.form K Classified.baseForm)

def changeTarget {X Y : Double.{u}} (e : Double.Equiv X Y) (K : Double.{v}) :
    Double.Equiv (Double.power K X) (Double.power K Y) where
  hom := ⟨fun z => e.hom.comp z,fun _ _ _ => rfl⟩
  inv := ⟨fun z => e.inv.comp z,fun _ _ _ => rfl⟩
  left _ := Hom.ext fun _ => e.left _
  right _ := Hom.ext fun _ => e.right _

open CategoryTheory in
theorem transport {X Y : Double.{u}} (e : Double.Equiv X Y)
    (h : IsCompleteSegalSpaceSpec (obj X)) : IsCompleteSegalSpaceSpec (obj Y) := by
  let a : obj Y ≅ obj X := ⟨map e.inv,map e.hom,
    congrArg map (show e.hom.comp e.inv = Hom.id Y from Hom.ext (fun z => e.right z)),
    congrArg map (show e.inv.comp e.hom = Hom.id X from Hom.ext (fun z => e.left z))⟩
  let _ : IsIso a.hom := ⟨a.inv,a.hom_inv_id,a.inv_hom_id⟩
  have sq : IsPullback a.hom a.hom (𝟙 (obj X)) (𝟙 (obj X)) := IsPullback.of_horiz_isIso ⟨rfl⟩
  exact isCompleteSegalSpaceSpec_of_isPullback sq (isReedyFibration_of_isIso _) h h h

theorem ordinaryPower (q : IsCompleteSegalSpaceSpec (obj E)) :
    IsCompleteSegalSpaceSpec (obj (Double.power (interpretation w t).total E)) := by
  have s := ordinary w t q
  rw [arrowCode] at s
  exact transport ((Pi.exponential (interpretation w t).forget (Classified.objects w).forget).trans
    (changeTarget (Classified.Presentation.objectIso w) _)) s

include w in
theorem shapePower {I : Cube sig} (K : Shape I) (q : IsCompleteSegalSpaceSpec (obj E)) :
    IsCompleteSegalSpaceSpec (obj (Double.power (shapeObj K) E)) := by
  have s := shapes w K q
  rw [shapeCode] at s
  exact transport ((identify (Classified.objects w).forget K).trans
    (changeTarget (Classified.Presentation.objectIso w) _)) s

end
end RSTT.Simplicial.Split.ClosedGeometry
