import FlatParameters.SingletonMap
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation

#print axioms SingletonMap.Fiber.ready
#print axioms SingletonMap.Lines.typed
#print axioms SingletonMap.Base.deriveTyped
#print axioms SingletonMap.specializedTyped
#print axioms SingletonMap.stationaryTyped
#print axioms SingletonMap.automatic
#print axioms SingletonMap.interval
#print axioms SingletonMap.named
#print axioms SingletonMap.marked
#print axioms SingletonMap.complete
#print axioms SingletonMap.present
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
    (``SingletonMap.Fiber.ready,[``SingletonMap.Fiber.proofChecked,
      ``GluingHorn.feTyped]),
    (``SingletonMap.Lines.typed,[``SingletonMap.Lines.proofChecked,
      ``SingletonMap.Fiber.ready,
      ``GlobalChoice.enlargeTyped]),
    (``SingletonMap.Base.deriveTyped,[``SingletonMap.Base.proofChecked]),
    (``SingletonMap.specializedTyped,[``SingletonMap.Lines.typed,
      ``VerticalTransport.stableTyped,
      ``Stationary.constantTyped,
      ``GlueLift.decodeTyped]),
    (``SingletonMap.stationaryTyped,[``SingletonMap.specializedTyped,
      ``GlueLift.applyGraph,
      ``Realization.inferTyped]),
    (``SingletonMap.automatic,[``SingletonMap.stationaryTyped,
      ``SingletonMap.Base.deriveTyped,
      ``Triangle.promoteTyped]),
    (``SingletonMap.interval,[``SingletonMap.automatic,
      ``Diagram38.Interval.walkTyped]),
    (``SingletonMap.named,[``SingletonMap.interval,
      ``Diagram38.testsOfName]),
    (``SingletonMap.marked,[``SingletonMap.named,
      ``MarkedNames.packTyped]),
    (``SingletonMap.complete,[``SingletonMap.marked,
      ``Diagram38.packTyped]),
    (``SingletonMap.present,[``SingletonMap.complete,
      ``SingletonMap.etaNames,
      ``FamilyPaths.alongTyped,
      ``Diagram38.RBeta])]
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
    if seen.contains ``GluingHorn.unary then
      throwError "Unexpected reliance on the unrestricted estimates in {n}"
    for d in required do
      unless seen.contains d do throwError "Missing {d} in {n}"
  logInfo m!"Verified {tests.length} proof dependency tests."
