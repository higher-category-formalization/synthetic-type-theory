import SpaceFamilies
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Simplicial.SpaceFamilies

#print axioms factor_syntax
#print axioms factor_probe
#print axioms lifts_trivial
#print axioms witness_extend
#print axioms classifier_trivial
#print axioms relative
#print axioms Center.raw_lies
#print axioms Center.value_pull
#print axioms Center.vertical
#print axioms Center.typed
#print axioms Probe.family
#print axioms coverage
#print axioms CategoryTest.criterion
#print axioms CategoryTest.coherent
#print axioms Center.marked
#print axioms NotTiny.no_transpose

open Lean in
run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.SpaceFamilies).isPrefixOf (privateToUserName n)
    then acc.push n else acc) (#[] : Array Name)
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in SpaceFamilies."
