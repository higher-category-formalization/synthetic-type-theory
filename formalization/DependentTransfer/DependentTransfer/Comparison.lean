import DependentTransfer.Twice

namespace RSTT.Simplicial.Split.External.DepTransfer
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open Segal.Yoneda
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

namespace Curried

variable (I J : Input.{u}) (a : Hom terminal I.X)
  (h : IsReedyLeftFibration (map J.p))
variable (k : Hom (U I a).total J.X)

open CategoryTheory YonedaArrowComparison LeanFormalizations.Quasicategories
theorem evalAt {W} (b : Hom W (S I J a k)) :
    (Sec.var J.p (k.comp (center I a))).map.comp ((ev I J a k).comp b) =
      (sections I J a k W b).map.comp (pin I a W) := by
  have q := Probe.sections_pull (T I) (out I a) (Z I J a k) (.id _) b
  exact congrArg (fun s => (Sec.map s).comp (pin I a W)) q.symm

include h in
theorem witness : ∃ e : Hom (S I J a k)
    (Sec.context J.p ((k.comp (Pairs.close (T I) (out I a))).comp (readPoint I a))),
    Levelwise e ∧ ∀ {W} (b : Hom W (S I J a k)),
    (Sec.var J.p ((k.comp (Pairs.close (T I) (out I a))).comp (readPoint I a))).map.comp (e.comp b) =
      (sections I J a k W b).map.comp (pin I a W) := by
  have r : (k.comp (Pairs.close (T I) (out I a))).comp (readPoint I a) =
      k.comp (center I a) := congrArg k.comp (pack_point I a)
  rw [r]
  exact ⟨ev I J a k,equivalence I J a h k,evalAt I J a k⟩

include h in
theorem along (g : arrows (obj I.X) (Native.vertex a) ⟶ obj J.X) :
    IsIso (toKanHomotopyCategory.map (verticalSlicePointEvaluation (map J.p) g
      (constantArrowPoint (obj I.X) (Native.vertex a)))) := by
  let k := Native.read ((presentation I a).hom ≫ g)
  obtain ⟨e,he,r⟩ := witness I J a h k
  refine VerticalSlice.transfer_iso J.p (k.comp (Pairs.close (T I) (out I a))) (readPoint I a)
    e (sections I J a k) (Probe.sections_pull (T I) (out I a) (Z I J a k)) r he
    (Lines.presentation I a).iso g _ ?_ ?_
  · change _ = map (Pairs.close (T I) (out I a)) ≫ map (Native.read _)
    rw [Native.read_map,presentation,Iso.trans_hom,← Category.assoc,← Category.assoc]
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ _)
      (congrArg map (Pairs.open_close (T I) (out I a))).symm)
  · have u : VerticalSlice.vertex (readPoint I a) = ArrowColumns.point (Lines.unit I a) :=
      congrArg ArrowColumns.point (Lines.point_eq I a)
    rw [u]
    exact (Lines.presentation I a).identity

end Curried

end
end RSTT.Simplicial.Split.External.DepTransfer
