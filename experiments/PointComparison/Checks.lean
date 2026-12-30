import PointComparison
import Replay
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean

run_cmd do
  let env ← getEnv
  if env.contains `RSTT.Displayed.Derivation.pointOn then
    throwError "The displayed baseline must not contain pointOn"
  let some (.inductInfo baseline) := env.find? `RSTT.Displayed.Derivation
    | throwError "Missing A"
  let common := baseline.ctors.map (·.getString!)
  let withJ := env.contains `RSTT.Displayed.Tm.j
  for family in [`RSTT.Displayed.Derivation, `RSTT.Absolute.Derivation,
      `RSTT.Ordinary.Derivation, `RSTT.Evaluation.Derivation, `RSTT.Variable.Derivation,
      `RSTT.Evaluation.FromC, `RSTT.Ordinary.FromE, `RSTT.Variable.FromE,
      `RSTT.Evaluation.FromVar] do
    for rule in ["idElim", "jBeta", "jEq"] do
      unless env.contains (Name.str family rule) == withJ do
        throwError "Inconsistent J presentation in {family} at {rule}"
  logInfo m!"Annotated J in all five systems and four replay sources: {withJ}"
  for (n, rule) in [(`RSTT.Evaluation.Derivation, "evalPoint"),
                    (`RSTT.Variable.Derivation, "evalVar"),
                    (`RSTT.Ordinary.Derivation, "pointOn")] do
    let some (.inductInfo d) := env.find? n | throwError "Missing {n}"
    let ctors := d.ctors.map (·.getString!)
    unless ctors.contains rule && ctors.filter (· != rule) == common do
      throwError "{n} must add exactly {rule} to A"
  for n in [`RSTT.Evaluation.FromC.replay, `RSTT.Ordinary.FromE.replay,
      `RSTT.Variable.FromE.replay, `RSTT.Evaluation.FromVar.replay,
      `RSTT.Displayed.Derivation.point, `RSTT.Displayed.Grid.iso, `RSTT.Absolute.Global.absolute,
      `RSTT.Displayed.ProductExtension.fullCurry, `RSTT.Interpretation.sameRestriction,
      `RSTT.Interpretation.sectionAlong,
      `RSTT.Absolute.ProductExtension.both, `RSTT.Absolute.ProductExtension.ofTwoVariables,
      `RSTT.Ordinary.ProductExtension.ofTwoVariables, `RSTT.Ordinary.Derivation.pointOn,
      `RSTT.Displayed.compareRedundant, `RSTT.Displayed.fullEval, `RSTT.Displayed.byBoundary,
      `RSTT.Displayed.fromEvaluation, `RSTT.Absolute.noGlobalPair, `RSTT.Absolute.localPair,
      `RSTT.Ordinary.Overlap.dependent, `RSTT.Ordinary.Six.lands, `RSTT.Ordinary.Six.agreement] do
    unless env.contains n do throwError "Missing {n}"
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT).isPrefixOf n then acc.push n else acc) (#[] : Array Name)
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{n} depends on unexpected axiom {ax}"
  logInfo m!"Checked {names.size} RSTT declarations across the five systems."

#print axioms RSTT.Ordinary.evalPoint
#print axioms RSTT.Ordinary.FromE.replay
#print axioms RSTT.Evaluation.FromC.replay
#print axioms RSTT.Evaluation.FromVar.replay
#print axioms RSTT.Variable.FromE.replay
