import SimplicialModels
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT RSTT.Ordinary RSTT.Simplicial RSTT.Simplicial.Transfer
open RSTT.Simplicial.Transfer.Double RSTT.Simplicial.Families

universe u v w

noncomputable example {A : Ty sig 0 0} (h : IsType start .nil A) :
    HasType start .nil (.restriction horn₂₁)
      ((Ty.diagram (simplex 2) A).arrow (.diagram horn₂₁ A)) :=
  hornTyped h

example (X : Double.{u}) (W : Double.{w}) (d : Horn W X) :
    Nonempty (Triangle d) → ∃ g : Hom W (Double.power (geo (simplex 2)) X),
      (interpreted X).comp g = d := by
  rintro ⟨x⟩
  exact ⟨x.map,by rw [interpreted_eq]; exact (Diagrams.asLift x).lies⟩

noncomputable example (C : Cat.{u,v}) {W : Double.{w}} (d : Horn W C.object) :
    Triangle d :=
  Nerve.fill C d

example (X : Double.{u}) : WallExtension X ↔ RectangleTest (a22 X) := wall_a22 X

example (C : Cat.{u,v}) : WallExtension C.object := Nerve.wall C

example (C : Cat.{u,v}) : Weighted.BoundaryTest
    (Weighted.restriction (inclusion (hornInSimplex 3 2)) C.object) :=
  tetrahedron _ (Nerve.wall C)

#print axioms interpretedMatching
#print axioms hornWall
#print axioms tetrahedron
#print axioms Stages.separation
#print axioms Parameters.onNerves
#print axioms Parameters.unique
#print axioms Parameters.criterion
#print axioms Parameters.onHorn
#print axioms Sec.eta
#print axioms Extension.name_pull
#print axioms Extension.eval_boundary
#print axioms Extension.eval_beta
#print axioms Extension.eta
#print axioms pointOn
#print axioms Code.typed
#print axioms Code.evalEq
#print axioms Code.evalBeta
#print axioms Code.appBeta
#print axioms Code.asSection
#print axioms Code.restriction_independent
#print axioms Code.pointOn
#print axioms Code.shapeBeta
#print axioms Code.shapeEta
#print axioms Code.ordinaryBeta
#print axioms Code.ordinaryEta
#print axioms Code.rebase
#print axioms Code.subst
#print axioms Rect.retract
#print axioms interpreted_eq
#print axioms wall_extends
#print axioms Nerve.diagonal
#print axioms Nerve.bool_example

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.Families).isPrefixOf n then acc.push n else acc) (#[] : Array Name)
  for n in [``Extension.classify, ``Code.typed, ``Code.applies, ``Rect.retract,
      ``Nerve.bool_example, ``interpreted_eq] do
    unless names.contains n do throwError "Missing declaration {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{n} depends on unexpected axiom {ax}"
  logInfo m!"Checked {names.size} declarations in the simplicial family experiment."
