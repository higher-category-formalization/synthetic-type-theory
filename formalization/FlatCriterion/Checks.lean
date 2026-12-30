import FlatCriterion
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.FlatCriterion

#print axioms groupoidal_iff
#print axioms ends
#print axioms null_iff
#print axioms discrete_iff
#print axioms canonical
#print axioms interpreted

open Lean in
run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.FlatCriterion).isPrefixOf (privateToUserName n)
    then acc.push n else acc) (#[] : Array Name)
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in FlatCriterion."
