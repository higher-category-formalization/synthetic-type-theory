import ClosedGeometry.Source
import SectionTransfer.Css

/-! Equivalence at every closed type in the one-declaration model,
including ordinary and shape exponents. -/
namespace RSTT.Simplicial.Split.ClosedGeometry
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

open RSTT.RezkComparison.Internal
open Classified (B root interpretation)
open RSTT.RezkComparison RSTT.RezkComparison.Fillers

variable {E : Double.{u}} (w : IsReedyFibrant (obj E))
  {A : Ty sig 0 0} (t : IsType B .nil A)

theorem closedName : Named (@(Classified.model w).table) root A (interpretation w t) := by
  have k : ((Classified.model w).env Free.Γ).pull (FreeSegal.input w) = root := by
    apply congrArg₂ Env.mk
    · apply Hom.ext
      intro m n z
      exact Prod.ext rfl (Subtype.ext (funext fun i => Fin.elim0 i))
    · exact funext fun i => Fin.elim0 i
  exact k ▸ External.name_pull (M := Classified.model w) WF.nil
    ((Classified.model w).typeName (Descent.Coordinates.family (.nil WF.nil) t)) (FreeSegal.input w)

theorem source_test :
    Classified.Valid w (Fillers.criterion A) ↔ Triv (Pasting.Finite.source (interpretation w t).total) := by
  let y := interpretation w t
  have u := closedName w t
  have d := Open.Relative.contr_name WF.nil (nameSource y t u)
  exact (Classified.root_test w (criterionForm t) (.pi u d)).trans
    ((Classified.universal y (Open.Relative.contr (overX y))).trans
      ((Classified.contraction (overX y)).trans
        ((rectangleTest _).symm.trans ((comparison y).test.trans (rectangleTest _)))))

theorem closed_css :
    Classified.Valid w (rezk A) ↔ IsCompleteSegalSpaceSpec (obj (interpretation w t).total) := by
  rw [Classified.internal w t,closed_segal w t,source_test w t]
  exact and_congr_right fun s => Pasting.Finite.source_iff s

theorem closed_rezk :
    Nonempty (interpretation w (rezkForm t)).Value ↔
      IsCompleteSegalSpaceSpec (obj (interpretation w t).total) :=
  (Classified.valid_iff w _).symm.trans (closed_css w t)

theorem ordinary (q : IsCompleteSegalSpaceSpec (obj E)) :
    IsCompleteSegalSpaceSpec (obj (interpretation w (t.arr Classified.baseForm)).total) :=
  (closed_rezk w _).mp (Classified.ordinaryRezk w t q)

theorem shapes {I : Cube sig} (K : Shape I) (q : IsCompleteSegalSpaceSpec (obj E)) :
    IsCompleteSegalSpaceSpec (obj (interpretation w (Diagram.form K Classified.baseForm)).total) :=
  (closed_rezk w _).mp (Classified.shapeRezk w K q)

end
end RSTT.Simplicial.Split.ClosedGeometry
