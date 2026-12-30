import DependentTransfer.Transfer

namespace RSTT.Simplicial.Split.External.DepTransfer
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open Segal.Yoneda
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

/-- Read a term by computing a judgmentally equal one. -/
theorem readBy {L : Open.Profile} {M : Open.Model.{u} L} {n m : ℕ} {D : Base (language L) n}
    {Γ : Ctx sig n m} {W : Double.{u}} {e : Env (stage D) m W} {f g : Tm sig n m}
    {A : Ty sig n m} {T : FamilyAt W} {s : T.Value}
    (l : Legal (@M.table) Γ e) (j : TmEq D Γ f g A) (v : Named (@M.table) e A T)
    (r : Eval (@M.table) e g (T.elem s)) : Eval (@M.table) e f (T.elem s) := by
  let h := j.regular.ctx.wf
  obtain ⟨t,x,y⟩ := Agrees.atName ((M.result j).2 l) h j.regular.out.1 v
  have p := y.agree r h (by rw [Tagged.Ty.elem_type,Tagged.Ty.elem_type]) j.regular.out.2.2
  rw [← p]
  exact x

namespace Curried
abbrev A := X₂.sub TSub.shift
abbrev pos : Tm sig 0 3 := .var 1
abbrev src := A.curried (outgoing A pos) P
abbrev tgt := fiberAt P (root pos)
def typed : HasType B context (dependentEval pos) (src.arrow tgt) :=
  cov.family.uncurryMap.composeArrow (InitialObject.evaluation cov.family (rootTyped basePoint))

def computes : TmEq B context (dependentEval pos) (evid pos) (src.arrow tgt) := by
  let d : IsType B context src := cov.family.curried
  have j := d.newest
  unfold src at j
  rw [Ty.curried_sub,outgoing_sub] at j
  have q := evaluationAt (basePoint.wk d) (cov.wk d).family j
  refine .trans (.piEta typed) (.lamEq d ?_)
  rw [show tgt = fiberAt P (root pos) from rfl, fiberAt,Ty.inst_sub,root_sub]
  simp only [dependentEval,Tm.compose_sub,InitialObject.eval_sub,root_sub]
  exact q

end Curried

end
end RSTT.Simplicial.Split.External.DepTransfer
