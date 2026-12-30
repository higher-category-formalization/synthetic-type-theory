import FlatParameters.MarkedDisplay
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open RSTT.FlatParameters.Probes

#print axioms Distribute.splitTyped
#print axioms Distribute.lawTyped
#print axioms Distribute.assocTyped
#print axioms Distribute.swapTyped
#print axioms Distribute.reverseTyped
#print axioms MarkDistribution.sumTyped
#print axioms MarkDistribution.powerTyped
#print axioms MarkDistribution.fiberTyped
#print axioms MarkDistribution.displayTyped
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
    (``Distribute.splitTyped,[``Distribute.leftReady,``Distribute.rightReady,``ShortSeam.ready,``qinv]),
    (``Distribute.lawTyped,[``Distribute.splitTyped,``Distribute.byEquivReady]),
    (``Distribute.assocTyped,[``Distribute.Nest.assocChecked,``qinv]),
    (``Distribute.swapTyped,[``Distribute.Switch.swapChecked,``qinv]),
    (``Distribute.reverseTyped,[``GluingHorn.feTyped,``qinv]),
    (``MarkDistribution.sumTyped,[``Distribute.lawTyped,``Distribute.assocTyped,``Distribute.swapTyped,
      ``PairPaths.proofTyped0,``Distribute.sumTyped,``Distribute.piTyped]),
    (``MarkDistribution.powerTyped,[``Relative.strongChecked,``Distribute.reverseTyped,``Distribute.lawTyped]),
    (``MarkDistribution.fiberTyped,[``MarkDistribution.eraseTyped,``MarkDistribution.Small.inductionChecked,``MarkDistribution.sumTyped]),
    (``MarkDistribution.displayTyped,[``MarkDistribution.sumTyped,``MarkDistribution.powerTyped,``Comparison.etaTyped])]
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
