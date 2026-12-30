import Parameters
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean

run_cmd do
  let env ← getEnv
  for n in [`RSTT.Ordinary.Derivation, `RSTT.Evaluation.Derivation,
      `RSTT.Displayed.Derivation, `RSTT.Parameter.Derivation.pointOn] do
    if env.contains n then throwError "Unexpected rule or system {n}"
  for n in [`RSTT.Parameter.Derivation.point, `RSTT.Parameter.Derivation.star,
      `RSTT.Parameter.Derivation.idElim, `RSTT.Parameter.Derivation.evalPoint,
      `RSTT.Parameter.Derivation.decodeUnit, `RSTT.Parameter.Derivation.displayEq,
      `RSTT.Parameter.Derivation.regular, `RSTT.Parameter.Derivation.natural,
      `RSTT.Parameter.admissible, `Parameters.specialize, `Parameters.decodeAlong,
      `Parameters.underElement, `Parameters.sections, `Parameters.Assignment.compute,
      `Parameters.unclassified, `Parameters.Classification.restriction, `Parameters.Horn.compare,
      `Parameters.Horn.invariant, `Parameters.Horn.manyFillersLifted, `Parameters.Horn.manyFillersCoded] do
    unless env.contains n do throwError "Missing declaration {n}"
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Parameter).isPrefixOf n || (`Parameters).isPrefixOf n then acc.push n else acc)
    (#[] : Array Name)
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "Unexpected axiom {ax} for {n}"
  logInfo m!"Checked {names.size} declarations of RSTT.Parameter and Parameters."

#print axioms RSTT.Parameter.Derivation.regular
#print axioms RSTT.Parameter.Derivation.natural
#print axioms RSTT.Parameter.admissible
#print axioms Parameters.specialize
#print axioms Parameters.decodeAlong
#print axioms Parameters.Horn.invariant
#print axioms Parameters.Horn.manyFillersLifted
