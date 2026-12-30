import FlatParameters.SquareTransport
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation

#print axioms SquareTransport.Grid.ready
#print axioms SquareTransport.Open.typed
#print axioms SquareTransport.endpointTyped
#print axioms SquareTransport.transport
#print axioms SquareTransport.atPoint
#print axioms SquareTransport.fromFour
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
    (``SquareTransport.Grid.ready, [``SquareTransport.Grid.checked, ``GluingHorn.feTyped]),
    (``SquareTransport.Open.typed, [``SquareTransport.Grid.ready, ``SquareTransport.Faces.checked,
      ``EdgeComposition.compositionTyped1, ``Realization.allLinesTyped, ``GlueLift.identifyTyped]),
    (``SquareTransport.endpointTyped, [``Display.sectionAt, ``SquareTransport.chosenTyped]),
    (``SquareTransport.transport, [``SquareTransport.assigned, ``SquareTransport.Open.typed]),
    (``SquareTransport.atPoint, [``SquareTransport.transport, ``SquareTransport.sub_compare]),
    (``SquareTransport.fromFour, [``SquareTransport.transport, ``Triangle.promoteTyped])]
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
