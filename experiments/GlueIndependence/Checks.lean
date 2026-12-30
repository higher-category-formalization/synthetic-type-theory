import FlatParameters.Glue38
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation

#print axioms Diagram38.rebuildDecode
#print axioms Diagram38.rebuildingTyped
#print axioms Diagram38.sameRebuild
#print axioms Diagram38.restoreAction
#print axioms Diagram38.sameFromRecord
#print axioms Diagram38.etaTyped
#print axioms Diagram38.rebuildExpanded
#print axioms Glue36.Applied.sameTarget
#print axioms Glue36.Applied.independent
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
    (``Diagram38.rebuildDecode,[``Diagram38.sourceBeta,
      ``Diagram38.destBeta,
      ``Diagram38.arrowBeta,
      ``Glue36.Applied.bundle_eq]),
    (``Diagram38.rebuildingTyped,[``Diagram38.rebuildTyped,
      ``Diagram38.arrowTyped]),
    (``Diagram38.sameRebuild,[``Diagram38.rebuildingTyped,
      ``Diagram38.rebuildBeta]),
    (``Diagram38.restoreAction,[``Diagram38.action,
      ``Diagram38.rebuildCongr,
      ``Diagram38.rebuildDecode]),
    (``Diagram38.sameFromRecord,[``Diagram38.sameRebuild,
      ``Diagram38.rebuildDecode,
      ``Glue36.Applied.targetTyped]),
    (``Diagram38.etaTyped,[``Diagram38.Expansion.singleChecked,
      ``Diagram38.Expansion.checked,
      ``functionExtensionality]),
    (``Diagram38.rebuildExpanded,[``Diagram38.etaTyped,
      ``Diagram38.sameRebuild]),
    (``Glue36.Applied.sameTarget,[``Diagram38.sameDecode,
      ``Realization.lemma31Large,
      ``Diagram38.sameFromPath,
      ``Diagram38.sameFromRecord]),
    (``Glue36.Applied.independent,[``Glue36.Applied.sameTarget,
      ``Triangle.promoteTyped])]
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
