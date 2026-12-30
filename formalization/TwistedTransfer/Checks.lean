import TwistedTransfer
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.TwistedTransfer
#print axioms Relative.extend
#print axioms matching
#print axioms left
#print axioms row_compare
#print axioms classified
#print axioms realizes
#print axioms identify
#print axioms restrictCSS

open Lean in
run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`TwistedTransfer).isPrefixOf env.header.moduleNames[idx.toNat]!
      then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit."
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations."
