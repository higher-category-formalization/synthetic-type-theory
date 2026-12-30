import FlatParameters.Diagram38
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation

#print axioms Diagram38.fromFamilyTyped
#print axioms Diagram38.mapTyped
#print axioms Diagram38.action
#print axioms Diagram38.forwardTyped
#print axioms Diagram38.forwardAction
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
    (``Diagram38.fromFamilyTyped, [``Diagram38.cutTyped, ``SmallNames.cutTyped,
      ``Transport35.onChosen, ``MarkedNames.packTyped, ``Diagram38.sourceBeta,
      ``Diagram38.destBeta, ``Diagram38.arrowBeta]),
    (``Diagram38.forwardTyped, [``Diagram38.mapTyped, ``Diagram38.readTyped,
      ``Diagram38.testsTyped, ``Diagram38.witnessTyped, ``Diagram38.nameTyped]),
    (``Diagram38.forwardAction, [``Diagram38.forwardBeta, ``Diagram38.beta,
      ``Diagram38.viewBeta, ``Diagram38.sub_output])]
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
    for d in required do
      unless seen.contains d do throwError "Missing {d} in {n}"
  logInfo m!"Verified {tests.length} proof dependency tests."
