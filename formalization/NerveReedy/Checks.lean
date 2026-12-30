import NerveReedy
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Simplicial.Split.NerveReedy
open RSTT.Simplicial Lean

#print axioms weighted
#print axioms kan
#print axioms projection
#print axioms fibrant
#print axioms total_fibrant
#print axioms reedy
#print axioms left

run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`NerveReedy).isPrefixOf env.header.moduleNames[idx.toNat]! then acc.push n else acc)
    (#[] : Array Name)
  for n in [``projection, ``fibrant, ``total_fibrant, ``reedy, ``left] do
    unless names.contains n do throwError "Missing declaration {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in NerveReedy."

run_meta do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := #[``left]
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "Missing declaration {n}"
    todo := todo ++ c.type.getUsedConstants
    if let some body := c.value? (allowOpaque := true) then
      todo := todo ++ body.getUsedConstants
  for n in [``weighted, ``kan, ``projection, ``Transfer.Reedy.a29_test,
      ``Families.LiftComparison.Elements.witness] do
    unless seen.contains n do throwError "Missing proof dependency {n}"
  logInfo "Checked dependencies of the left fibration."
