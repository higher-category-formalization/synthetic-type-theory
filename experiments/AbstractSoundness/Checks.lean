import Lean
import AbstractSoundness

open RSTT.Classifying

#print axioms BaseEq.action
#print axioms Arrow.Agree.comp
#print axioms Code.represent
#print axioms Code.unique
#print axioms model
#print axioms Realization.Classifier.pull_comp
#print axioms Realization.Classifier.interpret_pull
#print axioms Realization.Classifier.interpret_change
#print axioms Realization.Classifier.Correspond.trans
#print axioms probe.classify
#print axioms probe.interpret
#print axioms probe_iff
#print axioms natural
#print axioms sound
#print axioms Extension.evaluate
#print axioms Extension.abstract_section
#print axioms Extension.natural
#print axioms jBeta
#print axioms Point.compare

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Classifying).isPrefixOf (privateToUserName n) then acc.push n else acc)
    (#[] : Array Name)
  for n in [``BaseEq.action, ``Arrow.Agree.comp, ``Code.represent, ``Code.unique, ``model,
      ``Realization.Classifier.interpret_pull, ``Realization.Classifier.pull_id,
      ``Realization.Classifier.pull_comp, ``Realization.Classifier.interpret_eq_iff,
      ``Realization.Classifier.Correspond.trans, ``Realization.Classifier.change,
      ``Realization.Classifier.interpret_change, ``probe.interpret, ``probe.detects, ``probe_iff, ``sound, ``independent, ``natural,
      ``substitution_congr, ``over_comp, ``restriction_natural, ``Extension.evaluate,
      ``Extension.abstract_section, ``Extension.natural, ``jBeta, ``Point.compare] do
    unless names.contains n do throwError "Missing declaration {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
        throwError "{n} depends on unexpected axiom {ax}"
  logInfo m!"Checked {names.size} Classifying declarations."
