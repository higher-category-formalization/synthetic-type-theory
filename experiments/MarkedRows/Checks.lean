import FlatParameters.MarkedGluing
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open RSTT.FlatParameters.Probes

#print axioms MarkedRows.verticalTyped
#print axioms MarkedRows.productTyped
#print axioms MarkedRows.generalTyped
#print axioms MarkedRows.diagramTyped
#print axioms MarkedRows.edgeTyped
#print axioms MarkedRows.lineLiftOfLocal
#print axioms MarkedRows.linePreservesOfLocal
#print axioms MarkedRows.classified
#print axioms MarkedRows.classifiedByDescent
#print axioms MarkedRows.onDecoder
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
    (``MarkedRows.verticalTyped,[``RelativeGluing.restrictions,``RelativeGluing.useFibersTyped,
      ``GluingHorn.rowTyped]),
    (``MarkedRows.productTyped,[``MarkedRows.forthChecked,``MarkedRows.backChecked,``GluingHorn.feTyped,``qinv]),
    (``MarkedRows.gateAtTyped,[``MarkedRows.productTyped,``MarkedRows.retractsTyped]),
    (``MarkedRows.columnTyped,[``MarkDistribution.fiberTyped,``MarkedRows.moveTyped]),
    (``MarkedRows.generalTyped,[``MarkedRows.columnTyped,``MarkedRows.agreementChecked]),
    (``MarkedRows.diagramTyped,[``MarkedRows.generalTyped,``MarkDistribution.displayTyped,
      ``MarkedRows.restrictTyped,``MarkedRows.gatePiReady]),
    (``MarkedRows.guidedTyped,[``MarkedRows.diagramTyped,``MarkedRows.gateAtTyped,
      ``MarkedRows.verticalTyped,``MarkedRows.simpleTyped,``RelativeGluing.sumAtTyped]),
    (``MarkedRows.edgeTyped,[``RelativeGluing.diagonalRuleTyped,``RelativeGluing.localRuleTyped,
      ``RelativeGluing.diagonalCutTyped,``MarkedRows.guidedTyped,``MarkedRows.gateTyped,
      ``MarkedRows.pullChecked]),
    (``MarkedRows.lineLiftOfLocal,[``MarkedRows.supplyChecked,``MarkedRows.edgeTyped,
      ``MarkedRows.chooseReady]),
    (``MarkedRows.linePreservesOfLocal,[``MarkedRows.supplyChecked,``MarkedRows.edgeTyped,
      ``MarkedRows.arbitraryChecked,``LocalSelection.reattach]),
    (``MarkedRows.classified,[``MarkedRows.lineLiftOfLocal,``MarkedRows.linePreservesOfLocal,
      ``MarkedRows.throughGraph,``GlueLift.openSelection,``Realization.allLinesTyped]),
    (``MarkedRows.classifiedByDescent,[``MarkedRows.classified,``Descent.locality]),
    (``MarkedRows.onDecoder,[``MarkedRows.classifiedByDescent,``Categories.decoder,``GlueLift.keepsIdentity])]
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
