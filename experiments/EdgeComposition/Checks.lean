import FlatParameters.EdgeComposition
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation

#print axioms EdgeComposition.lowerAtTyped
#print axioms EdgeComposition.expansionTyped
#print axioms EdgeComposition.tapeTyped
#print axioms EdgeComposition.recognizeTyped
#print axioms EdgeComposition.comparisonTyped
#print axioms EdgeComposition.criteriaTyped
#print axioms EdgeComposition.Outer.cocartTyped
#print axioms EdgeComposition.Outer.representTyped
#print axioms EdgeComposition.Outer.transferTyped
#print axioms EdgeComposition.Outer.markedTyped
#print axioms EdgeComposition.squaresTyped
#print axioms EdgeComposition.compositionTyped0
#print axioms EdgeComposition.compositionTyped1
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
    (``EdgeComposition.lowerAtTyped,[``EdgeComposition.clipReady,
      ``EdgeComposition.nestReady,
      ``EdgeComposition.factorsReady,
      ``GluingHorn.boundChecked]),
    (``EdgeComposition.expansionTyped,[``EdgeComposition.lowerAtTyped,
      ``EdgeComposition.markTyped,
      ``EdgeComposition.piTyped,
      ``EdgeComposition.inheritsTyped]),
    (``EdgeComposition.tapeTyped,[``EdgeComposition.expansionTyped,
      ``EdgeComposition.exchangeTyped]),
    (``EdgeComposition.recognizeTyped,[``RelativeGluing.diagonalRuleTyped,
      ``RelativeGluing.localRuleTyped,
      ``EdgeComposition.curryTyped]),
    (``EdgeComposition.comparisonTyped,[``EdgeComposition.tapeTyped,
      ``EdgeComposition.recognizeTyped,
      ``EdgeComposition.compareTwoChecked]),
    (``EdgeComposition.criteriaTyped,[``EdgeComposition.rightTyped,
      ``EdgeComposition.facesTyped,
      ``EdgeComposition.comparisonTyped]),
    (``EdgeComposition.Outer.cocartTyped,[``EdgeComposition.frontTyped,
      ``EdgeComposition.Inner.composeTyped,
      ``EdgeComposition.Outer.Corner.pathTyped,
      ``EdgeComposition.Outer.Cocart.resultBeta]),
    (``EdgeComposition.Outer.representTyped,[``Matching.readTyped,
      ``Matching.sideTyped,
      ``EdgeComposition.curryTyped]),
    (``EdgeComposition.Outer.transferTyped,[``EdgeComposition.Outer.cocartTyped,
      ``EdgeComposition.Outer.initialTyped,
      ``EdgeComposition.Outer.sideTyped,
      ``Matching.preTyped]),
    (``EdgeComposition.Outer.markedTyped,[``EdgeComposition.Outer.transferTyped,
      ``EdgeComposition.Outer.representTyped,
      ``EdgeComposition.Outer.secondTyped,
      ``Matching.applyOrderTyped]),
    (``EdgeComposition.squaresTyped,[``EdgeComposition.Outer.markedTyped,
      ``EdgeComposition.criteriaTyped,
      ``Promotion.Squares.overEdgeTyped,
      ``EdgeComposition.ViaSquare.fillerTyped]),
    (``EdgeComposition.compositionTyped0,[``EdgeComposition.ViaSquare.squares,
      ``EdgeComposition.Total.restore0,
      ``EdgeComposition.Unsort.checked0,
      ``Triangle.retractionTyped,
      ``functionExtensionality,
      ``EdgeComposition.Goal.beta]),
    (``EdgeComposition.compositionTyped1,[``EdgeComposition.ViaSquare.squares,
      ``EdgeComposition.Total.restore1,
      ``EdgeComposition.Unsort.checked1,
      ``Triangle.retractionTyped,
      ``GlobalChoice.enlargeTyped,
      ``EdgeComposition.Goal.beta])]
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
