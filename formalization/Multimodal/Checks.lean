import Multimodal
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.Modal

#print axioms Access.sub
#print axioms Admits.comp
#print axioms inaccessible
#print axioms Step.stable
#print axioms Step.preserves
#print axioms motive_beta
#print axioms motive_sub

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Modal).isPrefixOf (privateToUserName n)
    then acc.push n else acc) (#[] : Array Name)
  for n in [``Access.sub,
      ``Admits.comp,
      ``inaccessible,
      ``Step.stable,
      ``Step.preserves,
      ``motive_beta,
      ``motive_sub] do
    unless names.contains n do throwError "Missing {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in Multimodal."
