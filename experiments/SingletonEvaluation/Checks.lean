import FlatParameters.SingletonEvaluationFixed
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation

#print axioms SingletonMap.evTyped
#print axioms SingletonMap.extendTyped
#print axioms SingletonMap.sectionPathTyped
#print axioms SingletonMap.evLeftTyped
#print axioms SingletonMap.evRightTyped
#print axioms SingletonMap.evEquiv
#print axioms SingletonMap.comparisonTyped
#print axioms SingletonMap.evaluationBeta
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
    (``SingletonMap.evTyped,[``SingletonMap.mapSort,
      ``RelativeGluing.mapping]),
    (``SingletonMap.extendTyped,[``SingletonMap.moveTyped,
      ``Judges.transport,
      ``Diagram38.Interval.walkAt]),
    (``SingletonMap.sectionPathTyped,[``SingletonMap.motiveTyped,
      ``SingletonMap.motiveBeta,
      ``Judges.j]),
    (``SingletonMap.evLeftTyped,[``SingletonMap.compareTyped,
      ``SingletonMap.sectionPathTyped,
      ``Mixed.bodyTyped]),
    (``SingletonMap.evRightTyped,[``SingletonMap.evExtension,
      ``SingletonMap.centerRefl]),
    (``SingletonMap.evEquiv,[``SingletonMap.evLeftTyped,
      ``SingletonMap.evRightTyped,
      ``QuasiInverse.isEquivTyped]),
    (``SingletonMap.comparisonTyped,[``SingletonMap.evEquiv,
      ``SingletonMap.fixedFunctions,
      ``Diagram38.Projection.fixedTyped,
      ``Diagram38.Interval.constantBeta]),
    (``SingletonMap.evaluationBeta,[``SingletonMap.evBeta])]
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
