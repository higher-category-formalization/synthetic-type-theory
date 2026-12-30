import FlatParameters.TotalReflectionFlat
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation

#print axioms TotalReflection.smallTyped
#print axioms TotalReflection.largeTyped
#print axioms TotalReflection.flatSmall
#print axioms TotalReflection.flatLarge
open Lean in
run_meta do
  let env ← getEnv
  let localDecl := fun n => match env.getModuleIdxFor? n with
    | none => false
    | some i => (`TriangulatedModel).isPrefixOf env.header.moduleNames[i.toNat]! ||
        (`FlatParameters).isPrefixOf env.header.moduleNames[i.toNat]! ||
        (`CubicalReflection).isPrefixOf env.header.moduleNames[i.toNat]! ||
        (`TriangulatedSyntax).isPrefixOf env.header.moduleNames[i.toNat]!
  let names := env.constants.fold (fun acc n _ =>
    if localDecl n then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations."
  let tests : List (Name × List Name) := [
    (``TotalReflection.smallTyped, [``TotalReflection.proofSmall, ``TotalReflection.criterionChecked]),
    (``TotalReflection.largeTyped, [``TotalReflection.proofLarge, ``TotalReflection.criterionChecked]),
    (``TotalReflection.flatSmall, [``TotalReflection.testSmall, ``TotalReflection.smallTyped]),
    (``TotalReflection.flatLarge, [``TotalReflection.testLarge, ``TotalReflection.largeTyped])]
  for (n, required) in tests do
    let mut seen : NameSet := {}
    let mut todo := [n]
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      unless localDecl k do continue
      let some ci := env.find? k | continue
      todo := ci.type.getUsedConstants.toList ++ todo
      if let some v := ci.value? (allowOpaque := true) then
        todo := v.getUsedConstants.toList ++ todo
    if seen.contains ``totalTyped then
      throwError "Unexpected use of forward totalization in {n}"
    for d in required do
      unless seen.contains d do throwError "Missing {d} in {n}"
  logInfo m!"Verified {tests.length} proof dependency tests."
