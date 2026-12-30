import OpenReedy.Relative

/-! Supply an ordinary hypothesis by a section in the semantic model.
The section need not be definable by a closed term. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {L : Profile} {M : Open.Model.{u} L} {n m : Nat}
  {B : Base (language L) n} {Γ : Ctx sig n m} {A : Ty sig n m}
  {W U : Double.{u}} {T : FamilyAt W}

def supply {D : Open.Stage n} (e : Env D m W) (s : T.Value) : Env D (m+1) W :=
  (e.extend T).pull (graph s)

variable {D : Open.Stage n} {e : Env D m W}

theorem here (s : T.Value) : (supply (T := T) e s).vars 0 = T.elem s := rfl

theorem before (s : T.Value) (i : Fin m) : (supply (T := T) e s).vars i.succ = e.vars i := rfl

theorem bind_pull (s : T.Value) (g : Hom U W) :
    (supply (T := T) e s).pull g = supply (T := T.pull g) (e.pull g) (s.pull g) := by
  apply congrArg (Env.mk _)
  funext i
  cases i using Fin.cases <;> rfl

theorem input_pull (h : WF D.cube D.faces) (l : Legal (@M.table) Γ e) (g : Hom U W) :
    Legal (@M.table) Γ (e.pull g) := by
  have y : Reindexes (@M.table) e (e.pull g) Point.var Tm.var g :=
    ⟨⟨.id h,rfl⟩,fun i => Eval.var _ i⟩
  intro i
  have r := (l i).action y
  rw [Ty.ps_id,Ty.sub_id] at r
  exact r

theorem extendInput (h : WF D.cube D.faces) (l : Legal (@M.table) Γ e)
    (d : Named (@M.table) e A T) (s : T.Value) :
    Legal (@M.table) (Γ.snoc A) (supply (T := T) e s) :=
  input_pull (M := M) h (l.snoc h d) (graph s)

theorem discharge {e : Env (stage B) m W} (h : WF B.cube B.faces) (l : Legal (@M.table) Γ e)
    (d : Named (@M.table) e A T) (s : T.Value) {z}
    (j : Derivation B (Γ.snoc A) z) : At (@M.table) (supply (T := T) e s) z :=
  (M.result j).2 (extendInput (M := M) h l d s)

theorem name_pull (h : WF D.cube D.faces) (d : Named (@M.table) e A T)
    (g : Hom U W) : Named (@M.table) (e.pull g) A (T.pull g) := by
  have y : Reindexes (@M.table) e (e.pull g) Point.var Tm.var g :=
    ⟨⟨.id h,rfl⟩,fun i => Eval.var _ i⟩
  have r := d.action y
  rw [Ty.ps_id,Ty.sub_id] at r
  exact r

theorem eval_pull {a v} (h : WF D.cube D.faces) (d : Eval (@M.table) e a v)
    (g : Hom U W) : Eval (@M.table) (e.pull g) a (v.pull g) := by
  have y : Reindexes (@M.table) e (e.pull g) Point.var Tm.var g :=
    ⟨⟨.id h,rfl⟩,fun i => Eval.var _ i⟩
  have r := d.action y
  rw [Tm.ps_id,Tm.sub_id] at r
  exact r

end
end RSTT.Simplicial.Split.External
