import FlatParameters.Glue36Preserves
import Lean.Util.CollectAxioms
import Lean.Elab.Command
open RSTT RSTT.FlatParameters RSTT.FlatParameters.Derivation

#print axioms Glue36.Reindex.ready
#print axioms Glue36.Stretch.ready
#print axioms Glue36.Motion.shiftTyped
#print axioms Glue36.Motion.climbTyped
#print axioms Glue36.Anchor.ready
#print axioms Glue36.Agreement.ready
#print axioms Glue36.Seam.ready
#print axioms Glue36.Recover.ready
#print axioms Glue36.Witness.ready
#print axioms Glue36.MarkRow.ready
#print axioms Glue36.Family.ready1
#print axioms Glue36.Closing.finalTyped
#print axioms Glue36.preservesTyped
#print axioms Glue36.entireTyped0
#print axioms Glue36.entireTyped1
#print axioms Glue36.Applied.glueFromFour
#print axioms Glue36.Applied.glueByDescent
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
    (``Glue36.Reindex.ready,[``Glue36.Reindex.sameChecked,
      ``Glue36.Reindex.simplified,
      ``GluingHorn.feTyped]),
    (``Glue36.Stretch.ready,[``Glue36.Reindex.ready,
      ``Glue36.Stretch.checked]),
    (``Glue36.Motion.shiftTyped,[``Glue36.Window.readyTyped,
      ``Glue36.Segments.checked01,
      ``Glue36.Slide.checked1,
      ``Transport35.criterionTyped,
      ``Transport35.Combination.ready0,
      ``Glue36.Reindex.ready,
      ``Relative.Lattice.joinBTyped]),
    (``Glue36.Motion.climbTyped,[``Glue36.Window.readyTyped,
      ``Glue36.Segments.checked10,
      ``Glue36.Slide.checked0,
      ``Glue36.Stretch.ready]),
    (``Glue36.Anchor.ready,[``Glue36.Anchor.initial,
      ``Glue36.Anchor.inductiveReady]),
    (``Glue36.Agreement.ready,[``Glue36.Anchor.ready,
      ``Glue36.Agreement.readReady]),
    (``Glue36.Seam.ready,[``Glue36.Agreement.ready,
      ``Glue36.Seam.proofChecked]),
    (``Glue36.Recover.ready,[``Glue36.Seam.ready,
      ``Glue36.Slot.collectChecked,
      ``Glue36.Slot.ready]),
    (``Glue36.Witness.ready,[``Glue36.Recover.ready,
      ``Glue36.Restore.proofChecked]),
    (``Glue36.MarkRow.ready,[``Glue36.Visible.proofChecked,
      ``Glue36.Witness.ready,
      ``Glue36.RowCheck.checked]),
    (``Glue36.Family.ready1,[``Glue36.MarkRow.ready,
      ``Glue36.Family.proofChecked1]),
    (``Glue36.Closing.finalTyped,[``Glue36.Family.ready0,
      ``Glue36.Family.ready1,
      ``Glue36.Open.pairwiseTyped,
      ``Glue36.Motion.replaceTyped,
      ``Glue36.Open.throughTyped,
      ``Glue36.Motion.shiftTyped,
      ``MarkedRows.edgeTyped,
      ``Glue36.Open.Components.pairBeta]),
    (``Glue36.preservesTyped,[``Glue36.Closing.finalTyped,
      ``Glue36.Closing.conditionSort,
      ``Glue36.Family.localitySort]),
    (``Glue36.entireTyped0,[``Glue36.preservesTyped,
      ``Transport35.close]),
    (``Glue36.entireTyped1,[``Glue36.preservesTyped,
      ``Transport35.close]),
    (``Glue36.Applied.glueFromFour,[``Glue36.preservesTyped,
      ``Glue36.Applied.presents,
      ``Glue36.Applied.classifiedWithProjection,
      ``Glue36.Motion.replaceTyped]),
    (``Glue36.Applied.glueByDescent,[``Glue36.Applied.glueFromFour,
      ``Probes.Descent.locality])]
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
