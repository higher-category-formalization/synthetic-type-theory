import OpenReedy.Basic
import OpenReedy.Assignments
import SegalParameter.Free

/-!
# An actual assignment of the single free declaration

Every Reedy fibrant bisimplicial set supplies the display. The arity is
empty, so constructing the assignment and the input requires no global
point of the object.
-/
namespace RSTT.Simplicial.Split.FreeSegal
open Ordinary Transfer Transfer.Double Families Geometry Open Parameter
open Parameter.OpenCore
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open Descent Classifying Transfer.Reedy LeanFormalizations.CompleteSegalSpaces

variable {E : Double.{u}} (h : IsReedyFibrant (obj E))

def entry : Entry.{u} Free.slot where
  space := Geometry.base (arityBase theory.bare Free.slot)
  args := Open.empty _
  joint := Env.joint_nil _
  value := (constant h).pull (Split.forget _)

def reader : Open.Model.{u} [Free.slot] :=
  ⟨Free.valid,Table.snoc Table.empty (entry h),
    Admissible.empty.append (entry h) .nil⟩

theorem assigned : Free.Assigned (reader h).coords h := by
  let V := Declaration.family Free.valid Free.found
  obtain ⟨g,p,_⟩ := ((reader h).typeName V).slot (R := Free.slot) (i := 0)
    (η := Point.var) (τ := Tm.var) Free.found
  have u : (reader h).table Free.found = entry h := Table.snoc_last Table.empty (entry h)
  exact (congrArg Tagged.Ty.d p).trans (congrArg (fun a : Entry Free.slot => a.value.d) u)

def input : Double.Hom terminal ((reader h).coords.obj Free.Γ) :=
  Free.input (reader h).basic rfl

def predicate : TypeOver terminal.{u} := Free.predicate (reader h).coords (input h)

end
end RSTT.Simplicial.Split.FreeSegal
