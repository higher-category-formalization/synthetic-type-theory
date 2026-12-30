import ReedyYoneda.Native
import YonedaGeometry.Evaluation
import ArrowColumns.Comparison
import VerticalSlice.Transport

/-! Native covariant Yoneda by proof transfer through fixed-source lines. -/
open CategoryTheory LeanFormalizations.Quasicategories
open LeanFormalizations.CompleteSegalSpaces
open LeanFormalizations.CompleteSegalSpaces.YonedaArrowComparison

namespace RSTT.Simplicial.Split.External
open Transfer Transfer.Double Transfer.Reedy Families Parameter
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

namespace Lines
variable (I : Input.{u}) (a : Hom terminal I.X)

def presentation : ArrowColumns.Presentation a (Lines.target I a) (unit I a) where
  e := represents I a
  natural _ _ := rfl
  target b := (onPath I a b).2
  unit := recoverPath I a (constant I a)

theorem slice (h : IsReedyLeftFibration (map I.p)) :
    IsIso (toKanHomotopyCategory.map (verticalSlicePointEvaluation (map I.p)
      (YonedaArrowComparison.target (obj I.X) (Native.vertex a))
      (constantArrowPoint (obj I.X) (Native.vertex a)))) :=
  let P := presentation I a
  VerticalSlice.transfer_iso I.p (Lines.target I a) (unit I a) (ev I a)
    (sections I a) (Probe.sections_pull (T I) (arrows I a) (D I a))
    (evalAt I a) (equivalence I a h) P.iso _ _ P.over_base P.identity

theorem arrow (h : IsReedyLeftFibration (map I.p)) :
    IsIso (toKanHomotopyCategory.map (arrowEvaluation (map I.p) (Native.vertex a))) := by
  have := slice I a h
  rw [arrowEvaluation,Functor.map_comp]
  infer_instance

theorem join (h : IsReedyLeftFibration (map I.p)) (c : IsCompleteSegalSpaceSpec (obj I.X)) :
    IsIso (toKanHomotopyCategory.map (covariantYonedaEvaluation (map I.p) (Native.vertex a))) :=
  (isIso_covariantYonedaEvaluation_iff_arrowEvaluation c (Native.vertex a) I.hp).mpr
    (arrow I a h)

end Lines

namespace Native
variable {E X : BisimplicialSet.{u}}

private theorem reduce
    (Q : ∀ {E X : BisimplicialSet.{u}}, (E ⟶ X) → Vertex X → Prop)
    (h : ∀ (I : Input.{u}) (a : Hom terminal I.X), IsReedyLeftFibration (map I.p) →
      Q (map I.p) (vertex a)) {p : E ⟶ X} (hx : IsReedyFibrant X) (hp : IsReedyLeftFibration p)
    (a : Vertex X) : Q p a := by
  obtain ⟨Y,rfl⟩ : ∃ Y : Double.{u}, obj Y = X := ⟨_,presented X⟩
  obtain ⟨F,rfl⟩ : ∃ F : Double.{u}, obj F = E := ⟨_,presented E⟩
  obtain ⟨b,rfl⟩ : ∃ b : Hom terminal Y, vertex b = a := ⟨_,at_vertex a⟩
  obtain ⟨q,rfl⟩ : ∃ q : Hom F Y, map q = p := ⟨_,read_map p⟩
  exact h ⟨Y,F,hx,q,hp.1⟩ b hp

/-- The fixed-source arrow statement only needs a Reedy fibrant base. -/
theorem arrow {p : E ⟶ X} (hx : IsReedyFibrant X) (hp : IsReedyLeftFibration p) (a : Vertex X) :
    IsIso (toKanHomotopyCategory.map (arrowEvaluation p a)) :=
  reduce (fun p a => IsIso (toKanHomotopyCategory.map (arrowEvaluation p a)))
    Lines.arrow hx hp a

/-- The actual HCFP join evaluation is invertible in the Kan homotopy category. -/
theorem yoneda {p : E ⟶ X} (hx : IsCompleteSegalSpaceSpec X)
    (hp : IsReedyLeftFibration p) (a : Vertex X) :
    IsIso (toKanHomotopyCategory.map (covariantYonedaEvaluation p a)) :=
  (isIso_covariantYonedaEvaluation_iff_arrowEvaluation hx a hp.1).mpr (arrow hx.1.1 hp a)

end Native
end
end RSTT.Simplicial.Split.External
