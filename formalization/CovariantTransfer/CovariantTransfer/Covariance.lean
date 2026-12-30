import CovariantTransfer.Inputs
import FreeSegal.Diagrams
import ReedyModel.Parameter.Covariance

/-! Compare the actual covariance formula to the family of contractions
of the A.29 display. All three parts are read in the semantic graph. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

namespace Input
variable (I : Input.{u})

abbrev root := emptyAt terminal.{u}
abbrev X₀ : FamilyAt terminal.{u} := Tagged.Ty.leaf 0 (constant I.h).d (.id _)
abbrev lines := FreeSegal.diagram I.X₀ line
abbrev firstFiber := I.atMap ((Lower.source I.X).comp (Covariance.asPower I.h).hom)
abbrev startTy := I.lines.sigma I.firstFiber
abbrev paramMap := (Covariance.parameter I.h I.hp).hom
abbrev onLine := I.atMap (Lift.line I.paramMap)
abbrev extTy := Tagged.Ty.extension Lower.inside I.onLine (Lift.boundary I.paramMap)
abbrev cov := I.startTy.pi (Open.Relative.contr I.extTy)

theorem xName : Named (@I.model.table) root carrier I.X₀ := by
  have v := I.baseName root Point.var Tm.var WF.nil
  have k : I.baseTy terminal = I.X₀ := congrArg (Tagged.Ty.leaf 0 (constant I.h).d)
    (Free.intoTerminal _ _)
  exact k ▸ v

theorem initialName : Named (@I.model.table) (root.extend I.lines)
    (Segal.initialFiber coeff) I.firstFiber := by
  let e := root.extend I.lines
  let j := Shape.Inclusion.ofEmpty (T := theory) line
  let b := Restriction.noneOn line I.X₀.name (p := I.X₀.d.p)
  let U := I.X₀.pull (fst terminal (geo line))
  have z : Eval (@I.model.table) e (.var 0) (I.lines.newest) := .var _ 0
  have y := Eval.eval (T := U.pull (over I.lines.projection (geo line)))
    (b := b.pull (over I.lines.projection (geo (.empty interval))))
    (s := fresh I.lines.forget) j (r := zero) typedZero ⟨WF.nil,.truth⟩ z
  let v : (I.baseTy I.lines.total).Value :=
    ⟨(Lower.source I.X).comp (Covariance.asPower I.h).hom,rfl⟩
  apply I.familyName e _ _ WF.nil v
  let g := Families.pair (.id _) (point (D := line) e.pts typedZero ⟨WF.nil,.truth⟩)
  let t := fresh I.lines.forget
  have k : (uncurry t.map).comp g = v.map := by
    apply Hom.ext
    intro m n z
    refine congrArg ((t.map.app z).app) (Prod.ext rfl ?_)
    let w := (point (D := lo) e.pts typedZero ⟨WF.nil,.refl typedZero⟩).app z
    have r := (congrArg Lower.lowFace.hom.app
      (Families.Covariant.Start.pt_unique (Lower.lowFace.inv.app w))).trans (Lower.lowFace.right w)
    exact congrArg Lower.i.app r.symm
  have j := congrArg (Tagged.Elem.mk (I.baseTy I.lines.total).tag) k
  change Eval _ _ _ (Tagged.Elem.mk (I.baseTy I.lines.total).tag v.map)
  rw [← j]
  exact y

theorem startName : Named (@I.model.table) root (Segal.starts carrier coeff) I.startTy :=
  .sigma (FreeSegal.nameDiagram WF.nil I.xName line) I.initialName

abbrev openStart := root.extend I.startTy

theorem firstRead :
    Eval (@I.model.table) (I.openStart.over line) (Tm.var 0).fst.openSection
      ((I.baseTy (prod I.startTy.total Lower.L)).elem ⟨Lift.line I.paramMap,rfl⟩) := by
  let g := I.startTy.projection
  let Z := I.firstFiber.pull (Split.lift I.lines.d.p I.lines.name g)
  let T := I.lines.pull g
  have z : Eval (@I.model.table) I.openStart (.var 0)
      ((T.sigma Z).elem (fresh I.startTy.forget)) := .var _ 0
  have y := Eval.fst z
  let b := Restriction.noneOn line I.X₀.name (p := I.X₀.d.p)
  let U := I.X₀.pull (fst terminal (geo line))
  exact Ext.openSection WF.nil (.ofEmpty line) (U.pull (over g (geo line)))
    (b.pull (over g (geo (.empty interval)))) (s := first (b := Z.name) (fresh I.startTy.forget)) y

theorem sndRead :
    Eval (@I.model.table) (I.openStart.over lo) ((Tm.var 0).snd.ps .weaken)
      ((I.onLine.pull (Families.base _ Lower.i)).elem (Lift.boundary I.paramMap)) := by
  let g := I.startTy.projection
  let Z := I.firstFiber.pull (Split.lift I.lines.d.p I.lines.name g)
  let T := I.lines.pull g
  have z : Eval (@I.model.table) I.openStart (.var 0)
      ((T.sigma Z).elem (fresh I.startTy.forget)) := .var _ 0
  have y := (termMode (@I.model.table)).point WF.nil (Eval.snd z) lo
  change Eval _ _ _ (Tagged.Elem.mk I.onLine.tag (Lift.boundary I.paramMap).map)
  rw [Covariance.second]
  exact y

theorem liftName : Named (@I.model.table) I.openStart (Segal.liftFamily coeff) I.extTy := by
  refine Named.ext Lower.inside ?_ I.sndRead
  exact I.familyName _ _ _ (BaseMap.enter (B := nilStage) WF.nil line).wf
    ⟨Lift.line I.paramMap,rfl⟩ I.firstRead

theorem covName : Named (@I.model.table) root (Segal.isCovariant carrier coeff) I.cov :=
  .pi I.startName (Open.Relative.contr_name WF.nil I.liftName)

theorem comparison : I.cov.forget = Covariance.predicate I.h I.hp := rfl

theorem left : Nonempty I.cov.Value ↔ IsReedyLeftFibration (map I.p) :=
  Covariance.left I.h I.hp

end Input

end
end RSTT.Simplicial.Split.External
