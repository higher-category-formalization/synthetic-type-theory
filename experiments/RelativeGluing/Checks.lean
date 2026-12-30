import FlatParameters.RelativeGlueSquare
import FlatParameters.ShortEta
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open RSTT.FlatParameters.Derivation.GluingHorn

open RSTT.FlatParameters.Probes

open RSTT.FlatParameters.Derivation.RelativeGluing
#print axioms RelativeGluing.relativeSumTyped
#print axioms RelativeGluing.restrictions
#print axioms RelativeGluing.localIdTyped
#print axioms RelativeGluing.proved
#print axioms RelativeGluing.fromTests
#print axioms RelativeGluing.applyTo
#print axioms RelativeGluing.fromFamilies
#print axioms RelativeGluing.squareInner
#print axioms ShortSeam.typed
#print axioms ShortSeam.etaTyped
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
    (``RelativeGluing.relativeSumTyped,[``RelativeGluing.extendTyped,``RelativeGluing.chooseTyped,
      ``RelativeGluing.leftTyped,``RelativeGluing.rightTyped]),
    (``RelativeGluing.atGluedTyped,[``RelativeGluing.atFiberTyped,``RelativeGluing.localIdTyped,
      ``LocalFamilies.sigmaTyped,``LocalFamilies.piTyped]),
    (``RelativeGluing.restrictions,[``RelativeGluing.pathsTyped,``RelativeGluing.pathsBeta]),
    (``RelativeGluing.fiberHornTyped,[``RelativeGluing.relativeSumTyped,``RelativeGluing.fiberChecked]),
    (``RelativeGluing.appliedTyped,[``GluingHorn.LocalCut.innerTyped,``RelativeGluing.sumHornTyped,
      ``RelativeGluing.fiberHornTyped,``RelativeGluing.simpleTyped]),
    (``RelativeGluing.innerTyped,[``RelativeGluing.appliedTyped,``RelativeGluing.restrictions,
      ``Triangle.restrictedPath,``GluingHorn.feTyped]),
    (``RelativeGluing.proved,[``RelativeGluing.innerTyped,``RelativeGluing.simpOverTyped,
      ``RelativeGluing.rezkOverTyped,``RelativeGluing.atGluedTyped]),
    (``RelativeGluing.fromTests,[``Descent.locality,``RelativeGluing.innerSmall,``RelativeGluing.innerLarge,
      ``RelativeGluing.combineSmall,``RelativeGluing.combineLarge]),
    (``RelativeGluing.applyTo,[``RelativeGluing.sub_Glue,``RelativeGluing.sub_Tests,``RelativeGluing.sub_Map]),
    (``RelativeGluing.fromFamilies,[``RelativeGluing.fromTests,``RelativeGluing.applyTo,
      ``RelativeGluing.forgetLifts,``Triangle.promoteTyped]),
    (``RelativeGluing.squareInner,[``RelativeGluing.fromFamilies,``RelativeGluing.glueTyped,
      ``RelativeGluing.restrictSquare,``Triangle.inputComparison]),
    (``ShortSeam.typed,[``ShortSeam.homChecked,``Relative.strongChecked,``Seam.descentChecked]),
    (``ShortSeam.etaTyped,[``ShortSeam.etaChecked])]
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
