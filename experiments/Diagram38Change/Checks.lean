import FlatParameters.Diagram38Change
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation

#print axioms Diagram38.Change.moveTyped
#print axioms Diagram38.Change.recordPath
#print axioms Diagram38.Change.moveRefl
#print axioms Diagram38.Change.recordRefl
#print axioms Diagram38.Change.moveCongr
#print axioms Diagram38.Change.sub_move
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
    (``Diagram38.Change.moveTyped, [``Diagram38.Change.sameTyped, ``Judges.transport,
      ``Judges.reverse, ``Diagram38.RTyped]),
    (``Diagram38.Change.recordPath, [``Diagram38.Change.resultTyped, ``Diagram38.Change.inst_body]),
    (``Diagram38.Change.moveRefl, [``Diagram38.Change.alongRefl, ``reverseRefl]),
    (``Diagram38.Change.recordRefl, [``Diagram38.Change.resultRefl]),
    (``Diagram38.Change.moveCongr, [``convSub, ``Diagram38.Change.sub_result]),
    (``Diagram38.Change.sub_move, [``transport_sub, ``reverse_sub, ``Diagram38.sub_R])]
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
