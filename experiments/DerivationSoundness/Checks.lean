import Lean
import Descent

open RSTT.Descent

#print axioms invert
#print axioms motive
#print axioms Coordinates.Basic.realize
#print axioms Coordinates.Coherent.congr
#print axioms Coordinates.Coherent.points
#print axioms Coordinates.Coherent.subst
#print axioms Coordinates.Coherent.cut
#print axioms Coordinates.Coherent.appEq
#print axioms Coordinates.Coherent.pairEq
#print axioms Coordinates.Covers.glueEq
#print axioms Coordinates.Deep.motiveEq
#print axioms Coordinates.Basic.deepTrans
#print axioms DisplayFunctor.cartesian
#print axioms Coordinates.Equations.all
#print axioms Coordinates.Equations.laws
#print axioms Coordinates.Equations.realization
#print axioms Coordinates.Heads.compare
#print axioms Coordinates.Heads.tmRaw
#print axioms Coordinates.Heads.tyRaw
#print axioms Coordinates.criterion
#print axioms Examples.application
#print axioms Examples.firstProjection
#print axioms Examples.secondProjection
#print axioms Examples.evaluation
#print axioms Rigid.unique
#print axioms Status.analyze
#print axioms Status.projections
#print axioms Step.subject
#print axioms Spine.compute
#print axioms Spine.split
#print axioms Coordinates.spineCriterion
#print axioms Coordinates.Computes.back
#print axioms Coordinates.Equations.computes
#print axioms Coordinates.Heads.examples

#print axioms Examples.newRedex
#print axioms Access.fundamental
#print axioms Access.termination
#print axioms Access.jump
#print axioms Step.reindex
#print axioms Coordinates.Local.independent
#print axioms Coordinates.Faces.localLaws
#print axioms Coordinates.TreeIndependent.pull
#print axioms Coordinates.TreeIndependent.pullType

#print axioms Coordinates.Witness.restrict
#print axioms Coordinates.Witness.basic
#print axioms Coordinates.CastFree.coherent
#print axioms Coordinates.Computes.branches

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Descent).isPrefixOf (privateToUserName n) then acc.push n else acc)
    (#[] : Array Name)
  for n in [``invert,
      ``Access.fundamental,
      ``Access.termination,
      ``Access.jump,
      ``Step.reindex,
      ``Coordinates.Local.independent,
      ``Coordinates.Faces.localLaws,
      ``Coordinates.TreeIndependent.pull,
      ``Coordinates.TreeIndependent.pullType,
      ``motive,
      ``Coordinates.Basic.realize,
      ``Coordinates.Coherent.congr,
      ``Coordinates.Coherent.points,
      ``Coordinates.Coherent.subst,
      ``Coordinates.Coherent.cut,
      ``Coordinates.Coherent.appEq,
      ``Coordinates.Coherent.pairEq,
      ``Coordinates.Covers.glueEq,
      ``Coordinates.Deep.motiveEq,
      ``Coordinates.Basic.deepTrans,
      ``DisplayFunctor.cartesian,
      ``Coordinates.Equations.all,
      ``Coordinates.Equations.laws,
      ``Coordinates.Equations.realization,
      ``Coordinates.Heads.compare,
      ``Coordinates.Heads.tmRaw,
      ``Coordinates.Heads.tyRaw,
      ``Coordinates.criterion,
      ``Examples.application,
      ``Examples.firstProjection,
      ``Examples.secondProjection,
      ``Examples.evaluation,
      ``Rigid.unique,
      ``Status.analyze,
      ``Status.projections,
      ``Step.subject,
      ``Spine.compute,
      ``Spine.split,
      ``Coordinates.spineCriterion,
      ``Coordinates.Computes.back,
      ``Coordinates.Equations.computes,
      ``Coordinates.Heads.examples] do
    unless names.contains n do throwError "Missing declaration {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
        throwError "{n} depends on unexpected axiom {ax}"
  logInfo m!"Checked {names.size} Descent declarations."
