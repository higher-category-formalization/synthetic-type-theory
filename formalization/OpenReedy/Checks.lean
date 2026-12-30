import OpenReedy

open Lean RSTT.Simplicial.Split.Open

#print axioms substitution
#print axioms comparison
#print axioms Named.agree
#print axioms Eval.agree
#print axioms Result.symbolEq
#print axioms Result.points
#print axioms Result.star
#print axioms Result.jBeta
#print axioms sound
#print axioms openType
#print axioms openTerm
#print axioms Model.basic
#print axioms Model.equations
#print axioms Model.realization
#print axioms Model.recover
#print axioms Model.assigned_last
#print axioms Choices.split
#print axioms Model.application
#print axioms Model.unfoldLast
#print axioms Model.axiom46Section
#print axioms Model.axiom46_congr
#print axioms Model.relativeTerm_pull
#print axioms Model.discharge46
#print axioms Model.apply46

run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.Split.Open).isPrefixOf (privateToUserName n) then acc.push n
    else acc) (#[] : Array Name)
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Checked {names.size} open Reedy declarations."
