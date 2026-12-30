import RezkGeometry.Read
import FreeSegal.Comparison

/-! Interpreting §10 at the declaration of a free type. -/
namespace RSTT.Simplicial.Split.Classified
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
open RSTT.RezkComparison RSTT.RezkComparison.Fillers
open Pasting External
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000
set_option maxRecDepth 900

variable {X W V : Double.{u}} (h : IsReedyFibrant (obj X))

open Internal
abbrev Valid (A : Ty sig 0 0) := External.Real (model h) B .nil A

variable {A : Ty sig 0 0}

theorem root_test {Y : FamilyAt terminal.{u}} (t : IsType B .nil A)
    (a : Named (@(model h).table) root A Y) : Valid h A ↔ Nonempty Y.Value := by
  constructor
  · exact fun u => External.Real.atName (M := model h) u t (fun i => Fin.elim0 i) a
  · rintro ⟨y⟩ V e _
    have g : root.pull (Split.forget V) = e := by
      rcases e with ⟨p,f⟩
      have r : root.pts.comp (Split.forget V) = p := by
        apply Hom.ext
        intro m n z
        exact Prod.ext rfl (Subtype.ext (funext fun i => Fin.elim0 i))
      unfold Env.pull
      simp only [r]
      congr 1
      exact funext fun i => Fin.elim0 i
    exact ⟨Y.pull (Split.forget V),g ▸ External.name_pull (M := model h) WF.nil a (Split.forget V),⟨y.pull (Split.forget V)⟩⟩

def interpretation (t : IsType B .nil A) :=
  ((model h).typeAt (Descent.Coordinates.family (Γ := Free.Γ.tel) (.nil WF.nil) t)).pull (FreeSegal.input h)

theorem valid_iff (t : IsType B .nil A) : Valid h A ↔ Nonempty (interpretation h t).Value := by
  apply root_test h t
  have k : ((model h).env Free.Γ).pull (FreeSegal.input h) = root := by
    apply congrArg₂ Env.mk
    · apply Hom.ext
      intro m n z
      exact Prod.ext rfl (Subtype.ext (funext fun i => Fin.elim0 i))
    · exact funext fun i => Fin.elim0 i
  exact k ▸ External.name_pull (M := model h) WF.nil
    ((model h).typeName (Descent.Coordinates.family (.nil WF.nil) t)) (FreeSegal.input h)


theorem universal {W : Double.{u}} (T : FamilyAt W) (U : FamilyAt T.total) :
    Nonempty (T.pi U).Value ↔ Nonempty U.Value := Telescope.forallAt T.forget U.forget

theorem contraction {W : Double.{u}} (T : FamilyAt W) :
    Nonempty (Open.Relative.contr T).Value ↔ Triv T.projection := Telescope.contractible T.forget

theorem segal : Valid h (isSegal Free.X) ↔ IsSegalSpace (obj X) :=
  (valid_iff h (segalForm baseForm)).trans (FreeSegal.segalSpace h)

theorem criterion_test : Valid h (Fillers.criterion Free.X) ↔ Triv (overX h).projection := by
  have d := Open.Relative.contr_name WF.nil (nameSource h)
  exact (root_test h (criterionForm baseForm) (.pi (nameX h) d)).trans
    ((universal (objects h) (Open.Relative.contr (overX h))).trans (contraction (overX h)))

theorem all_test : Valid h (allData Free.X) ↔ Nonempty (choices h).Value :=
  (root_test h (allForm baseForm) (nameAll h)).trans
    ((universal (objects h) ((ys h).pi ((lines h).pi (choices h)))).trans
      ((universal (ys h) ((lines h).pi (choices h))).trans (universal (lines h) (choices h))))

end
end RSTT.Simplicial.Split.Classified
