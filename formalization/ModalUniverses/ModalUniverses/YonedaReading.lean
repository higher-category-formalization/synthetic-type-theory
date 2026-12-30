import ModalUniverses.YonedaComparison

/-! The square with the interpretation of the RSTT evaluation term.
Its horizontal change of presentation is natural for all probes. -/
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
open Parameter Parameter.ArrowColumns External
namespace Reading

variable (F : Hom C Spaces.{u}) (h : IsReedyFibrant (Reedy.obj C))
def input : External.Input.{u+1} :=
  ⟨C,_,h,display F,pull_fibration pointed F generic_left.1⟩
theorem left : IsReedyLeftFibration (Reedy.map (display F)) :=
  (test_iff _).mp (tests.pull (Families.Universe.pullback pointed F) tests.generic_pass)

local notation "I" => input F h

def convert (W : Double.{u+1}) : Hom W (based x) ≃ Hom W (Lines.A I x) :=
  (represents x W).trans (Lines.represents I x W).symm

theorem correspondence (s : Hom W (based x)) :
    (Lines.represents I x W (convert x F h W s)).val = (represents x W s).val :=
  congrArg Subtype.val ((Lines.represents I x W).apply_symm_apply _)

theorem natural (s : Hom W (based x)) (p : Hom Z W) :
    convert x F h Z (s.comp p) = (convert x F h W s).comp p :=
  (Lines.represents I x Z).injective (Subtype.ext ((correspondence x F h _).trans
    (congrArg (fun f => Hom.comp f (over p Pasting.Line)) (correspondence x F h s).symm)))

abbrev toRaw := convert x F h (based x) (.id _)
abbrev fromRaw := (convert x F h _).symm (.id _)

theorem right : (toRaw x F h).comp (fromRaw x F h) = .id _ :=
  (natural x F h (.id _) (fromRaw x F h)).symm.trans ((convert x F h _).apply_symm_apply _)

theorem inverse : (fromRaw x F h).comp (toRaw x F h) = .id _ := by
  apply (convert x F h _).injective
  exact (natural x F h _ _).trans (congrArg (fun f => Hom.comp f (toRaw x F h))
    ((convert x F h _).apply_symm_apply _))

theorem over_base : (Lines.target I x).comp (toRaw x F h) = target x :=
  ((Lines.presentation I x).target _).symm.trans
    ((congrArg Pasting.tgt (correspondence x F h (.id _))).trans ((presentation x).target _))

theorem identity : (toRaw x F h).comp (root x) = Lines.unit I x := by
  apply (Lines.represents I x _).injective
  apply Subtype.ext
  exact (congrArg (fun k => Hom.comp k (over (root x) Pasting.Line))
    (correspondence x F h (.id _))).trans
      ((presentation x).unit.trans (Lines.presentation I x).unit.symm)

def rebase (W : Double.{u+1}) :
    Sec (display F) ((Lines.target I x).comp (snd W (Lines.A I x))) ≃
      Sec (display F) ((target x).comp (snd W (based x))) where
  toFun t := ⟨t.map.comp (Families.base W (toRaw x F h)),
    (congrArg (fun f => Hom.comp f (Families.base W (toRaw x F h))) t.lies).trans
      (congrArg (fun f => Hom.comp f (snd W (based x))) (over_base x F h))⟩
  invFun t := ⟨t.map.comp (Families.base W (fromRaw x F h)),
    (congrArg (fun f => Hom.comp f (Families.base W (fromRaw x F h))) t.lies).trans
      (congrArg (fun f => Hom.comp f (snd W (Lines.A I x)))
        ((congrArg (fun f => Hom.comp f (fromRaw x F h)) (over_base x F h).symm).trans
          (congrArg (Lines.target I x).comp (right x F h))))⟩
  left_inv t := Sec.ext (Hom.ext fun z =>
    congrArg t.map.app (Prod.ext rfl (Hom.at (right x F h) z.2)))
  right_inv t := Sec.ext (Hom.ext fun z =>
    congrArg t.map.app (Prod.ext rfl (Hom.at (inverse x F h) z.2)))

def change (W : Double.{u+1}) : Hom W (Lines.S I x) ≃ Hom W (maps x F) :=
  ((Lines.sections I x W).trans (rebase x F h W)).trans (sections x F W).symm

theorem changes (t : Hom W (Lines.S I x)) (p : Hom Z W) :
    change x F h Z (t.comp p) = (change x F h W t).comp p := by
  apply (sections x F Z).injective
  rw [read_natural]
  have e := External.Probe.sections_pull (Lines.T I) (Lines.arrows I x) (Lines.D I x) t p
  let r := rebase x F h W (Lines.sections I x W t)
  let s := rebase x F h Z (Lines.sections I x Z (t.comp p))
  exact ((sections x F Z).apply_symm_apply s).trans ((congrArg (rebase x F h Z) e).trans
    (congrArg (fun z => Sec.pull z (over p (based x))) ((sections x F W).apply_symm_apply r).symm))

theorem agrees (t : Hom W (Lines.S I x)) :
    (eval x F).comp (change x F h W t) = (Lines.ev I x).comp t := by
  have e := (sections x F W).apply_symm_apply (rebase x F h W (Lines.sections I x W t))
  apply Hom.ext
  intro m n z
  apply Subtype.ext
  refine Prod.ext rfl ?_
  have q := Hom.at (congrArg Sec.map e) ((basepoint x W).app z)
  exact q.trans ((congrArg (Lines.sections I x W t).map.app
    (Prod.ext rfl (Hom.at (identity x F h) PUnit.unit))).trans
      (Hom.at (Lines.evalAt I x t) z).symm)

end Reading
end Diagrams.Yoneda
end
end RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel
