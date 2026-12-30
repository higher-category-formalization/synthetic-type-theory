import OrdinarySlice.Geometry
import NerveReedy
import ReedyYoneda

/-! The same evaluation on ordinary transformations, interpreted terms
and the fixed-source arrows of the vertically constant nerve. -/
open CategoryTheory LeanFormalizations.CompleteSegalSpaces
open LeanFormalizations.CompleteSegalSpaces.YonedaArrowComparison

namespace RSTT.Simplicial.Split.Parameter.OrdinarySlice.Ordinary
open Transfer Double Geometric Families Families.Covariant
open Transfer.NerveYoneda NerveYoneda.Family
open Families.LiftComparison Families.LiftComparison.Representable
open Transfer.Reedy External

universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def terminalSections {X E A : Double.{u}} (p : Hom E X) (f : Hom A X) :
    Sec p f ≃ Sec p (f.comp (snd terminal A)) where
  toFun s := s.pull (snd _ _)
  invFun s := s.pull (Families.pair (Split.forget A) (.id _))
  left_inv _ := rfl
  right_inv s := by
    apply Sec.ext
    apply Hom.ext
    intro m n z
    exact congrArg s.map.app (Prod.ext (Hom.at
      (Free.intoTerminal ((Split.forget A).comp (snd terminal A)) (fst terminal A)) z) rfl)

variable {C : Transfer.Cat.{u,u}} (F : NerveYoneda.Family.{u,u,u} C) (d : C.Obj)

def input : External.Input.{u} :=
  ⟨C.object, F.total, NerveReedy.fibrant C, F.π, NerveReedy.reedy F⟩

abbrev modelPresentation := Lines.presentation (input F) (global (pointAt d))

/-- The points of the interpreted product over targets and arrows. -/
def encode : NatMap (represent d) F ≃
    Hom terminal (Lines.S (input F) (global (pointAt d))) :=
  ((sections (F := F) (modelPresentation F d)).trans (terminalSections _ _)).trans
    (Lines.sections (input F) (global (pointAt d)) terminal).symm

theorem interpreted (t : NatMap (represent d) F) :
    (Sec.var F.π (global (pointAt d))).map.comp
      ((Lines.ev (input F) (global (pointAt d))).comp (encode F d t)) =
      (atElement (F := F) terminal (NerveYoneda.Yoneda.evaluation t)).map := by
  have h := Lines.evalAt (input F) (global (pointAt d)) (encode F d t)
  have e : Lines.sections (input F) (global (pointAt d)) terminal (encode F d t) =
      (sections (F := F) (modelPresentation F d) t).pull (snd terminal _) :=
    (Lines.sections (input F) (global (pointAt d)) terminal).apply_symm_apply _
  rw [e] at h
  have k := congrArg (fun k => (sections (F := F) (modelPresentation F d) t).map.comp
    ((Lines.unit (input F) (global (pointAt d))).comp k))
    (Free.intoTerminal (Split.forget terminal) (.id terminal))
  exact h.trans (k.trans (congrArg Sec.map (evaluates (modelPresentation F d) t)))

theorem commutes (t : NatMap (represent d) F) :
    constantArrowPoint (obj C.object) (ArrowColumns.vertex (global (pointAt d))) ≫
      (overEquiv (modelPresentation F d) t).val =
    ArrowColumns.point ((Sec.var F.π (global (pointAt d))).map.comp
      ((Lines.ev (input F) (global (pointAt d))).comp (encode F d t))) := by
  rw [interpreted]
  exact evaluation_at_identity (modelPresentation F d) t

theorem weak :
    HigherToposTheory.simplicialGeometricWeakEquivalences
      (arrowEvaluation (map F.π) (ArrowColumns.vertex (global (pointAt d)))) :=
  Native.arrowWeak (NerveReedy.fibrant C) (NerveReedy.left F) _

end
end RSTT.Simplicial.Split.Parameter.OrdinarySlice.Ordinary
