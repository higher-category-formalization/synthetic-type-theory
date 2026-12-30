import CoreComparison
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.FlatComparison

#print axioms full
#print axioms vertical
#print axioms unique
#print axioms row_iso
#print axioms lift_weak
#print axioms comparison_weak
#print axioms natural
#print axioms nerveCore_weak
#print axioms nerveCore_inclusion
#print axioms groupoidal
#print axioms coreLift_over
#print axioms coreLift_weak
#print axioms ResolvedCore.induced
#print axioms ResolvedCore.exists_counit

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.FlatComparison).isPrefixOf (privateToUserName n)
    then acc.push n else acc) (#[] : Array Name)
  for n in [``full,
      ``vertical,
      ``unique,
      ``row_iso,
      ``lift_weak,
      ``comparison_weak,
      ``natural,
      ``nerveCore_weak,
      ``nerveCore_inclusion,
      ``groupoidal,
      ``coreLift_over,
      ``coreLift_weak,
      ``ResolvedCore.induced,
      ``ResolvedCore.exists_counit] do
    unless names.contains n do throwError "Missing {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in CoreComparison."
