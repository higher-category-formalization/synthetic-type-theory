import Geometric
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean RSTT.Simplicial.Split

#print axioms Geometry.ground
#print axioms Geometry.telescope
#print axioms Geometry.mixed
#print axioms Geometry.move
#print axioms Geometry.member
#print axioms Geometry.evaluation
#print axioms Geometry.Branches.betaL
#print axioms Geometry.Branches.betaR
#print axioms Geometry.Branches.natural
#print axioms Geometry.separation
#print axioms Geometry.covers
#print axioms Geometry.theorem55
#print axioms Geometry.open55
#print axioms Geometry.segal55
#print axioms RSTT.Descent.Coordinates.Basic.faces_cartesian
#print axioms RSTT.Descent.Coordinates.Equations.realization

#print axioms RSTT.Descent.Coordinates.Witness.restrict
#print axioms Geometry.localOfWitness
#print axioms Geometry.basicOfWitness
#print axioms Geometry.Layout.conversion
#print axioms Geometry.Layout.extension_eq
#print axioms Geometry.Reader.witness

#print axioms Geometry.Reader.Action.basic
#print axioms Geometry.Reader.Action.coherent
#print axioms Geometry.Reader.Action.covers
#print axioms Geometry.Reader.Action.reduces

#print axioms Geometry.Named.unique
#print axioms Geometry.Named.substitute
#print axioms Geometry.Graph.factor
#print axioms Geometry.Graph.coherent
#print axioms Geometry.Graph.extEq
#print axioms Geometry.Graph.boundaryEq
#print axioms Geometry.Graph.jBeta
#print axioms Geometry.Graph.jEq
#print axioms Geometry.Graph.equations
#print axioms Geometry.Graph.realization
#print axioms Geometry.Graph.recover
#print axioms Geometry.Graph.matchBoth
#print axioms Geometry.Graph.segal55

#print axioms Geometry.Hull.closed
#print axioms Geometry.Consistent.convert
#print axioms Geometry.Consistent.paste
#print axioms Geometry.Consistent.total
#print axioms Geometry.Saturated.criterion
#print axioms Geometry.Saturated.recover
#print axioms Geometry.Named.stable

#print axioms RSTT.Simplicial.Split.chosenPaths_valid
#print axioms RSTT.Simplicial.Split.chosenPaths_injective
#print axioms RSTT.Simplicial.Split.Geometry.Layout.monic
#print axioms RSTT.Simplicial.Split.Geometry.Core.sections
#print axioms RSTT.Simplicial.Split.Geometry.Core.unique
#print axioms RSTT.Simplicial.Split.Geometry.Core.equations
#print axioms RSTT.Simplicial.Split.Geometry.Core.realization
#print axioms RSTT.Simplicial.Split.Geometry.Core.recover
#print axioms RSTT.Simplicial.Split.Geometry.Core.sound
#print axioms RSTT.Simplicial.Split.Geometry.Core.substType
#print axioms RSTT.Simplicial.Split.Geometry.Core.substTerm
#print axioms RSTT.Simplicial.Split.Geometry.Core.represented

#print axioms RSTT.Simplicial.Split.Geometry.Core.matchBoth
#print axioms RSTT.Simplicial.Split.Geometry.Core.criterion

run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    let u := privateToUserName n
    if (`RSTT.Simplicial.Split.Geometry).isPrefixOf u || (`RSTT.Descent).isPrefixOf u || (`RSTT.Classifying).isPrefixOf u then
      acc.push n else acc) (#[] : Array Name)
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Checked {names.size} declarations."
