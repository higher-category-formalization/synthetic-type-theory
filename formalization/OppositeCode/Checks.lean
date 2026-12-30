import OppositeCode
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Grothendieck.Diagram

#print axioms code_natural
#print axioms vertex
#print axioms edge
#print axioms recover
#print axioms isCocartesian
#print axioms localChoices
#print axioms classifier

open Lean in
run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      let mod := env.header.moduleNames[idx.toNat]!
      if (`Cocartesian).isPrefixOf mod || (`OppositeCode).isPrefixOf mod
      then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit."
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in Cocartesian and OppositeCode."
