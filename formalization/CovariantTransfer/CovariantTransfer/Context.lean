import CovariantTransfer.Covariance
import CovariantTransfer.Assume
import ReedyModel.Parameter.CovarianceStages

/-! Interpret a covariance hypothesis in the open model at every probe. -/
namespace RSTT.Simplicial.Split.External
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter Segal
open Transfer.Reedy LeanFormalizations.CompleteSegalSpaces
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open Descent.Coordinates (fiber family)

abbrev cf := covarianceForm coeffForm
abbrev ctx := (Ctx.nil.snoc (isCovariant carrier coeff) : Ctx sig 0 1)
abbrev shiftA := carrier.sub TSub.shift
abbrev shiftP := coeff.sub (TSub.lift TSub.shift)

def givenCov : Covariant ground ctx shiftA shiftP := by
  have a := cf.newest
  rw [isCovariant_sub] at a
  exact ⟨familyWk coeffForm cf,⟨.var 0,a⟩⟩

namespace Input
variable (I : Input.{u}) {W U : Double.{u}}

abbrev code := family (.nil WF.nil : WFContext ground .nil) cf

theorem classifier :
    (I.model.typeAt code).pull Free.empty = I.cov := by
  have x : Named (@I.model.table) root (isCovariant carrier coeff)
      ((I.model.typeAt code).pull Free.empty) := by
    have e : (I.model.env (fiber (.nil WF.nil : WFContext ground .nil))).pull Free.empty =
        root := by
      apply congrArg (Open.Env.mk _)
      funext j
      exact Fin.elim0 j
    exact e ▸ name_pull (M := I.model) WF.nil (I.model.typeName code) Free.empty
  exact x.agree I.covName WF.nil cf

theorem stageTest (g : Hom W terminal.{u}) :
    Nonempty (I.cov.pull g).Value ↔ Triv (tensor (.id W) (Extension.display Lower.i I.p)) :=
  Covariance.atStage I.h I.hp g

def witness (h : IsReedyLeftFibration (map I.p)) : I.cov.Value := (I.left.mpr h).some

def env (h : IsReedyLeftFibration (map I.p)) (g : Hom W terminal.{u}) :=
  (supply (T := I.cov) root (I.witness h)).pull g

theorem legal (h : IsReedyLeftFibration (map I.p)) (g : Hom W terminal.{u}) :
    Legal (@I.model.table) ctx (I.env h g) :=
  input_pull (M := I.model) WF.nil
    (extendInput (M := I.model) WF.nil (fun i => Fin.elim0 i) I.covName (I.witness h)) g

theorem useAt (h : IsReedyLeftFibration (map I.p)) (g : Hom W terminal.{u}) {z}
    (d : Derivation ground ctx z) : At (@I.model.table) (I.env h g) z :=
  (I.model.result d).2 (I.legal h g)

theorem stable (h : IsReedyLeftFibration (map I.p)) (g : Hom W terminal.{u}) (k : Hom U W) :
    (I.env h g).pull k = I.env h (g.comp k) := rfl

theorem choices (g : Hom W terminal.{u}) (s t : (I.cov.pull g).Value) :
    Nonempty ((I.cov.pull g).identity s t).Value :=
  Covariance.pathAt I.h I.hp g s t

end Input

end
end RSTT.Simplicial.Split.External
