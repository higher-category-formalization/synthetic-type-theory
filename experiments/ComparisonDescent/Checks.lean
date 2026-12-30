import FlatParameters.ComparisonConclusion
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open RSTT.FlatParameters.Derivation.GluingHorn

open RSTT.FlatParameters.Probes

#print axioms Descent.sorted
#print axioms Descent.onFlag
#print axioms Descent.allCubes
#print axioms Descent.projectionTests
#print axioms Descent.locality
#print axioms Descent.gluing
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
    (``Descent.sorted,[``Descent.insert,``Descent.branch,``Descent.compareChecked,``Descent.checked]),
    (``Descent.allSlots,[``Descent.slots,``Descent.select,``Descent.duplicate]),
    (``Descent.evaluateTest,[``Descent.alongList,``Descent.pairEqual]),
    (``Descent.fromSlots,[``Descent.evaluateTest,``Clipped.atChain,``Clipped.clipTyped]),
    (``Descent.onFlag,[``Descent.fromSlots,``Descent.allSlots,``Threshold.vertexDetection,
      ``Comparison.fromTests,``Comparison.uniformFace,``jointCubes]),
    (``Descent.fromTriangle,[``Descent.liftQuery,``Descent.probeBeta,``Comparison.finishAt,
      ``Comparison.fromTests,``Comparison.uniformFace]),
    (``Descent.flagBounds,[``Descent.onFlag,``Descent.fromTriangle,``Descent.compute]),
    (``Descent.atPoint,[``Descent.sorted,``Descent.flagBounds,``Threshold.inhabitedPoint,``Descent.changeTests]),
    (``Descent.allCubes,[``Descent.atPoint,``Descent.accumulate]),
    (``Descent.projectionTests,[``Descent.allCubes,``Unary.fromCubes,``Detection.liftingTestTyped]),
    (``Descent.locality,[``Descent.allCubes,``Unary.fromCubes,``Detection.detectLarge,
      ``Detection.readTyped,``Unary.unpackTyped]),
    (``Descent.gluing,[``Descent.locality,``Directed.localPointInner])]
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
    if seen.contains ``Comparison.flatBounds || seen.contains ``Threshold.gluingFromHigher || seen.contains ``Comparison.gluingFromPositive ||
        seen.contains ``GluingHorn.cutSquareTyped || seen.contains ``Directed.pointInner || seen.contains ``GluingHorn.unary then
      throwError "Unexpected reliance on the unrestricted estimates in {n}"
    for d in required do
      unless seen.contains d do throwError "Missing {d} in {n}"
  logInfo m!"Verified {tests.length} proof dependency tests."
