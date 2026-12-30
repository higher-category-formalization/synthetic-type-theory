import Diagrams
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean RSTT.Simplicial.Families.Covariant

#print axioms Start.initial
#print axioms Start.compare
#print axioms Start.test

run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    let u := privateToUserName n
    if (`RSTT.Simplicial.Split).isPrefixOf u ||
        (`RSTT.Simplicial.Transfer).isPrefixOf u || (`RSTT.Simplicial.Families).isPrefixOf u then
      acc.push n
    else acc) (#[] : Array Name)
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Checked {names.size} diagram declarations."
