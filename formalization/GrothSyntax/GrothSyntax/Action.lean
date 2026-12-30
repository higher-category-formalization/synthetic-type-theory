import GrothSyntax.Total
import CovariantTransfer.Transport

/-! Bind the actual input pair. Read the action of RS §8 from the legal
open environment, with the original edge and its initial point retained. -/
namespace RSTT.Simplicial.Split.Groth
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal External
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open FreeSegal.Transport

abbrev startForm := startsForm givenCov.family
abbrev args := ctx.snoc (starts shiftA shiftP)
abbrev argX := shiftA.sub TSub.shift
abbrev argP := shiftP.sub (TSub.lift TSub.shift)
abbrev c := givenCov.wk startForm

def arg : HasType ground args (.var 0) (starts argX argP) := by
  have z := startForm.newest
  rw [starts_sub] at z
  exact z

abbrev pathVar : Tm sig 0 2 := .fst (.var 0)
abbrev startVar : Tm sig 0 2 := .snd (.var 0)
abbrev pathForm : HasType ground args pathVar (.diagram line argX) := .fst arg
abbrev asEdge := Tm.extLam line pathVar.openSection
abbrev r := edgeIntro (lineStart pathForm) (lineEnd pathForm)
  pathForm.openSection (lineLow pathForm) (lineHigh pathForm)
abbrev out := action c.proof.term asEdge startVar
def output : HasType ground args out (fiberAt argP (.eval pathVar one)) :=
  c.act r (initial arg)

variable (I : Input.{u}) (h : IsReedyLeftFibration (map I.p)) {W : Double.{u}}
  (s : Hom W (Double.power Lower.L I.X))
  (p : Sec I.p ((Lower.source I.X).comp s))

abbrev slot := (Covariance.asPower I.h).inv.comp s
abbrev param := I.lines.projection.comp (slot I s)
abbrev T := I.lines.pull (param I s)
abbrev Z := I.firstFiber.pull (Split.lift I.lines.d.p I.lines.name (param I s))
abbrev pairTy := (T I s).sigma (Z I s)
abbrev lineSec : (T I s).Value := (fresh I.lines.forget).pull (slot I s)

def asPair : (pairTy I s).Value :=
  tuple (b := (Z I s).name) (lineSec I s) p

def argsEnv :=
  supply (T := pairTy I s) (I.env h (param I s)) (asPair I s p)

theorem startsName :
    Named (@I.model.table) (I.env h (param I s))
      (starts shiftA shiftP) (pairTy I s) := by
  have a := External.name_pull (M := I.model) WF.nil (I.startName.shift WF.nil I.cov)
    ((graph (I.witness h)).comp (param I s))
  rw [starts_sub] at a
  have b : pairTy I s = I.startTy.pull (param I s) :=
    congrArg (Tagged.Ty.mk I.startTy.tag) (Split.name_pull I.firstFiber.name (param I s))
  rw [b]
  exact a

theorem legal : Legal (@I.model.table) args (argsEnv I h s p) :=
  extendInput (M := I.model) WF.nil (I.legal h _) (startsName I h s) _

theorem readPair :
    Eval (@I.model.table) (argsEnv I h s p) (.var 0)
      ((pairTy I s).elem (asPair I s p)) := .var _ 0

theorem readPoint :
    Eval (@I.model.table) (argsEnv I h s p) startVar
      ((I.atMap ((Lower.source I.X).comp s)).elem p) := Eval.snd (readPair I h s p)

abbrev baseSec : (I.baseTy (prod W Lower.L)).Value := ⟨uncurry s, rfl⟩

theorem readLine :
    Eval (@I.model.table) ((argsEnv I h s p).over line) pathVar.openSection
      ((I.baseTy (prod W Lower.L)).elem (baseSec I s)) := by
  let g := param I s
  let b := Restriction.noneOn line I.X₀.name (p := I.X₀.d.p)
  let U := I.X₀.pull (fst terminal (geo line))
  exact Ext.openSection WF.nil (.ofEmpty line) (U.pull (over g (geo line)))
    (b.pull (over g (geo (.empty interval)))) (s := lineSec I s)
    (Eval.fst (readPair I h s p))

theorem readEdge :
    Eval (@I.model.table) ((argsEnv I h s p).over line) asEdge.openSection
      ((I.baseTy (prod W Lower.L)).elem (baseSec I s)) := by
  let b := Diagram.openBeta startForm.extend pathForm.openSection
  have d : Named (@I.model.table) ((argsEnv I h s p).over line) (argX.ps .weaken)
      (I.baseTy (prod W Lower.L)) := I.baseName _ _ _ (BaseMap.enter (B := nilStage) WF.nil line).wf
  have l := (legal I h s p).over WF.nil line
  obtain ⟨v,i,j⟩ := Agrees.atName ((I.model.result b).2 l)
    b.regular.ctx.wf b.regular.out.1 d
  have e := j.agree (readLine I h s p) b.regular.ctx.wf
    ((Tagged.Ty.elem_type _ _).trans (Tagged.Ty.elem_type _ _).symm)
    pathForm.openSection
  exact e ▸ i

abbrev lineZero := atZero (argsEnv I h s p) (B := ground) WF.nil
abbrev lineOne := atOne (argsEnv I h s p) (B := ground) WF.nil

theorem lifted :
    ∃ v : Sec I.p (uncurry s),
      Eval (@I.model.table) ((argsEnv I h s p).over line)
        (chosenLift c.proof.term asEdge startVar).openSection ((I.atMap (uncurry s)).elem v) ∧
      v.map.comp (lineZero I h s p) = p.map ∧
      Eval (@I.model.table) (argsEnv I h s p) out
        (((I.atMap (uncurry s)).elem v).pull (lineOne I h s p)) := by
  let e := argsEnv I h s p
  let A := I.baseTy W
  have b : Named (@I.model.table) (e.extend A) argP (fiberOn I W) :=
    I.familyName _ _ _ WF.nil ⟨A.newest.point,rfl⟩ (.var _ 0)
  obtain ⟨v,q,_,lo',hi'⟩ := Sections.liftLine (M := I.model) (T := A) (Z := fiberOn I W) (e := e) (B := ground) (Γ := args)
    (legal I h s p) b c r (initial arg) (baseSec I s) (readEdge I h s p)
  refine ⟨v,q,?_,hi'⟩
  have y := lo'.agree (readPoint I h s p) WF.nil ?_ (initial arg)
  · exact eq_of_heq (Tagged.Elem.mk.inj y).2
  · have z : (uncurry s).comp (lineZero I h s p) = (Lower.source I.X).comp s := by
      apply Hom.ext
      intro m n t
      refine congrArg ((s.app t).app) (Prod.ext rfl ?_)
      let w := (point (D := lo) e.pts typedZero ⟨WF.nil,.refl typedZero⟩).app t
      have k := (congrArg Lower.lowFace.hom.app
        (Families.Covariant.Start.pt_unique (Lower.lowFace.inv.app w))).trans (Lower.lowFace.right w)
      exact congrArg Lower.i.app k.symm
    have d : I.p.comp (v.map.comp (lineZero I h s p)) = I.p.comp p.map :=
      (congrArg (fun m => Hom.comp m (lineZero I h s p)) v.lies).trans (z.trans p.lies.symm)
    exact congrArg (I.atMap) d

end
end RSTT.Simplicial.Split.Groth
