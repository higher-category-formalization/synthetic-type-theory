import PointComparison.Evaluation
import Replay.Variable
import Lean.Elab.Command

/-! Inspect the isolated fragment before importing C or the tree translators. -/
open Lean

run_cmd do
  let env ← getEnv
  for n in [`RSTT.Ordinary.Derivation, `RSTT.Displayed.Derivation, `RSTT.Absolute.Derivation,
            `RSTT.Evaluation.Derivation.pointOn, `RSTT.Variable.Derivation.pointOn,
            `RSTT.Evaluation.FromC] do
    if env.contains n then throwError "Unexpected declaration in isolation check: {n}"
  for n in [`RSTT.Evaluation.Derivation.evalPoint, `RSTT.Evaluation.admissible,
            `RSTT.Variable.Derivation.evalVar, `RSTT.Variable.Derivation.evalPoint,
            `RSTT.Variable.admissible] do
    unless env.contains n do throwError "Missing {n}"

#print axioms RSTT.Evaluation.Derivation.regular
#print axioms RSTT.Evaluation.admissible
#print axioms RSTT.Variable.Derivation.regular
#print axioms RSTT.Variable.Derivation.evalPoint
#print axioms RSTT.Variable.admissible
