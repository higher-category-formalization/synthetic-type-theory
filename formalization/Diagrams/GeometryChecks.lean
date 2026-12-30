import Diagrams.Geometry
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

#print axioms Geometry.Reader.witness
#print axioms Geometry.localOfWitness

run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    let u := privateToUserName n
    if (`RSTT.Simplicial.Split.Geometry).isPrefixOf u then
      acc.push n else acc) (#[] : Array Name)
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Checked {names.size} declarations."
