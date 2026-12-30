import Foundation.Semantics
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean RSTT.Descent

#print axioms Coordinates.Basic.faces_cartesian
#print axioms Coordinates.Equations.realization
#print axioms Coordinates.criterion
#print axioms Coordinates.spineCriterion

#print axioms Access.termination
#print axioms Step.reindex
#print axioms Coordinates.Local.independent
#print axioms Coordinates.Faces.localLaws
#print axioms Coordinates.TreeIndependent.pull

#print axioms Coordinates.Witness.restrict
#print axioms Coordinates.CastFree.coherent

run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    let u := privateToUserName n
    if (`RSTT.Classifying).isPrefixOf u || (`RSTT.Descent).isPrefixOf u || (`RSTT.Semantics).isPrefixOf u then
      acc.push n else acc) (#[] : Array Name)
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Checked {names.size} declarations."
