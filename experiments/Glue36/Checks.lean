import FlatParameters.Glue36Endpoints
import FlatParameters.Glue36Flat
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation

#print axioms Glue36.gluingTyped
#print axioms Glue36.Open.atZero
#print axioms Glue36.Open.atOne
#print axioms Glue36.A4.casesTyped
#print axioms Glue36.A4.pointwiseOfEnds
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
    (``Glue36.gluingTyped, [``Glue36.Origin.ready, ``Glue36.Open.accordReady,
      ``Glue36.Markings.checked, ``Relative.Lattice.joinHTyped]),
    (``Glue36.Open.atZero, [``Glue36.Ends.projectionTyped, ``Glue36.Open.loBeta,
      ``Glue36.Ends.initialChecked, ``Matching.postTyped]),
    (``Glue36.Open.atOne, [``Glue36.Open.unitTyped, ``Glue36.Open.atTip,
      ``Glue36.Open.hiBeta, ``Glue36.Ends.finalChecked, ``Glue36.upperChecked]),
    (``Glue36.A4.casesTyped, [``Glue36.A4.sectionReady, ``Glue36.A4.testTyped,
      ``Glue36.A4.checked, ``Other.sumChecked]),
    (``Glue36.A4.pointwiseOfEnds, [``Glue36.A4.casesTyped, ``Glue36.A4.Test.small,
      ``Glue36.A4.Test.large, ``Glue36.A4.flatCell, ``TotalContraction.testAtTyped])]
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
