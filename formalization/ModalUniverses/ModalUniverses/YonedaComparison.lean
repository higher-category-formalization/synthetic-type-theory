import ModalUniverses.DiagramYoneda
import ReedyYoneda

/-! Transfer the lift proof to the HCFP covariant Yoneda evaluation.
All changes of line object, display and target fiber are explicit. -/
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.CompleteSegalSpaces
namespace RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Double
open RSTT.Simplicial.Transfer.Reedy RSTT.Simplicial.Families RSTT.Simplicial.Split
open RSTT.Simplicial.Transfer.Geometric RSTT.Simplicial.Families.Covariant
open RSTT.Simplicial.UniverseExtension Inverse
open RSTT.ModalSTT RSTT.ModalSTT.Directed
open Lock Rules OpenCodes.Geometry
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
namespace Diagrams.Yoneda
variable {C W Z : Double.{u+1}} (x : Hom Split.terminal.{u+1} C)
open Parameter Parameter.ArrowColumns
open LeanFormalizations.CompleteSegalSpaces.YonedaArrowComparison
open LeanFormalizations.Quasicategories HigherToposTheory

def into : Hom intervalObject Pasting.Line :=
  ⟨fun z => (Simplex.iso 1).toMap.app z,fun i _ z => (Simplex.iso 1).toMap.nat i z⟩
def back : Hom Pasting.Line intervalObject :=
  ⟨fun z => (Simplex.iso 1).inv.app z,fun i _ z => (Simplex.iso 1).inv.nat i z⟩

theorem low (W : Double.{u+1}) :
    (Families.base W into).comp (pinAt W 0) = Pasting.pin W Pasting.start := by
  apply Hom.ext
  intro m n z
  exact Prod.ext rfl (ArrowColumns.start m n)

theorem high (W : Double.{u+1}) :
    (Families.base W into).comp (pinAt W 1) = Pasting.pin W Pasting.finish := by
  apply Hom.ext
  intro m n z
  exact Prod.ext rfl (ArrowColumns.finish m n)

theorem low' (W : Double.{u+1}) :
    (Families.base W back).comp (Pasting.pin W Pasting.start) = pinAt W 0 := by
  rw [← low]
  exact Hom.ext fun _ => Prod.ext rfl ((Simplex.iso 1).left _)

theorem high' (W : Double.{u+1}) :
    (Families.base W back).comp (Pasting.pin W Pasting.finish) = pinAt W 1 := by
  rw [← high]
  exact Hom.ext fun _ => Prod.ext rfl ((Simplex.iso 1).left _)

def represents (W : Double.{u+1}) : Hom W (based x) ≃ ArrowColumns.Based x W where
  toFun f := ⟨(uncurry ((line x).comp f)).comp (Families.base W back),
    (congrArg (uncurry ((line x).comp f)).comp (low' W)).trans
      (congrArg (fun z => Hom.comp z f) (source x))⟩
  invFun t := Sec.extend (Split.forget W)
    ⟨curry (t.val.comp (Families.base W into)),
      (at_curry _ 0).trans ((congrArg t.val.comp (low W)).trans t.property)⟩
  left_inv f := by
    apply based_ext
    exact (uncurry_curry (((edge x).comp (over f intervalObject)).comp
      ((Families.base W back).comp (Families.base W into)))).trans
      (Hom.ext fun z => congrArg ((edge x).comp (over f intervalObject)).app
        (Prod.ext rfl ((Simplex.iso 1).left _)))
  right_inv t := by
    apply Subtype.ext
    exact (congrArg (fun f => Hom.comp f (Families.base W back))
      (uncurry_curry (t.val.comp (Families.base W into)))).trans
      (Hom.ext fun z => congrArg t.val.app (Prod.ext rfl ((Simplex.iso 1).right _)))

def presentation : ArrowColumns.Presentation x (target x) (root x) where
  e := represents x
  natural _ _ := rfl
  target b := congrArg (uncurry ((line x).comp b)).comp (high' _)
  unit := congrArg (fun f => Hom.comp f (Families.base _ back)) (refl x)

variable (F : Hom C Spaces.{u})

abbrev display := Sec.drop pointed F

def read (p : Hom W C) : Sec pointed (F.comp p) ≃ Sec (display F) p where
  toFun s := ⟨Sec.extend p s,rfl⟩
  invFun s := ⟨(Sec.var pointed F).map.comp s.map,by
    exact (congrArg (fun d => Hom.comp d s.map) (Sec.var pointed F).lies).trans
      (congrArg F.comp s.lies)⟩
  left_inv _ := rfl
  right_inv s := Sec.ext (Hom.ext fun z => Subtype.ext (Prod.ext (Hom.at s.lies z).symm rfl))

def sections (W : Double.{u+1}) :
    Hom W (maps x F) ≃ Sec (display F) ((target x).comp (snd W (based x))) :=
  let e : Hom W (maps x F) ≃ Sections.At pointed (family x F) W :=
    ⟨Sections.body,Sections.bind,Sections.eta,Sections.beta⟩
  e.trans (read F ((target x).comp (snd W (based x))))

def pack : Hom (values x F) (Sec.context (display F) ((target x).comp (root x))) :=
  Sec.extend (Split.forget _) (read F (((target x).comp (root x)).comp (Split.forget _))
    (Sec.var pointed (point x F)))

def unpack : Hom (Sec.context (display F) ((target x).comp (root x))) (values x F) :=
  Sec.extend (Split.forget _) ((read F _).symm (Sec.var (display F) ((target x).comp (root x))))

theorem unpack_pack : (unpack x F).comp (pack x F) = .id _ := rfl
theorem pack_unpack : (pack x F).comp (unpack x F) = .id _ :=
  Hom.ext fun z => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext z.property.symm rfl)))

def eval := (pack x F).comp (evaluate x F)

theorem eval_weak : Levelwise (eval x F) := by
  obtain ⟨h⟩ := eta x F
  obtain ⟨k⟩ := beta x F
  refine Deformation.weak (g:=(extend x F).comp (unpack x F)) h ?_
  exact ⟨(pack x F).comp (deformAt k (unpack x F)),
    congrArg (pack x F).comp (initialAt k _),
    (congrArg (pack x F).comp (finalAt k _)).trans (pack_unpack x F)⟩

theorem read_natural (b : Hom W (maps x F)) (p : Hom Z W) :
    sections x F Z (b.comp p) = (sections x F W b).pull (over p (based x)) := rfl

theorem evalAt (b : Hom W (maps x F)) :
    (Sec.var (display F) ((target x).comp (root x))).map.comp ((eval x F).comp b) =
      (sections x F W b).map.comp (basepoint x W) := rfl

theorem slice :
    IsIso (toKanHomotopyCategory.map (verticalSlicePointEvaluation (Reedy.map (display F))
      (YonedaArrowComparison.target (Reedy.obj C) (External.Native.vertex x))
      (constantArrowPoint (Reedy.obj C) (External.Native.vertex x)))) :=
  let P := presentation x
  VerticalSlice.transfer_iso (display F) (target x) (root x) (eval x F) (sections x F)
    (read_natural x F) (evalAt x F) (eval_weak x F) P.iso _ _ P.over_base P.identity

theorem arrowIso :
    IsIso (toKanHomotopyCategory.map (arrowEvaluation (Reedy.map (display F))
      (External.Native.vertex x))) := by
  have := slice x F
  rw [arrowEvaluation,Functor.map_comp]
  infer_instance

/-- The native map evaluates at the identity in the usual strict fiber. -/
theorem covariant (h : IsCompleteSegalSpaceSpec (Reedy.obj C)) :
    simplicialGeometricWeakEquivalences
      (covariantYonedaEvaluation (Reedy.map (display F)) (External.Native.vertex x)) :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).mpr
    ((isIso_covariantYonedaEvaluation_iff_arrowEvaluation h (External.Native.vertex x)
      (pull_fibration pointed F generic_left.1)).mpr (arrowIso x F))

theorem native (h : IsCompleteSegalSpaceSpec (Reedy.obj C)) (v : Vertex (Reedy.obj C)) :
    simplicialGeometricWeakEquivalences (covariantYonedaEvaluation (Reedy.map (display F)) v) := by
  have e := covariant (External.Native.toPoint v) F h
  rw [External.Native.at_vertex] at e
  exact e

end Diagrams.Yoneda
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
