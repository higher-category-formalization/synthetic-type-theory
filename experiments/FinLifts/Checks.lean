import FinLifts
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.FinLifts

#print axioms Reversal.iso
#print axioms cocartesian_iff
#print axioms cocart
#print axioms marked_iff
#print axioms inert_lift
#print axioms everywhere
#print axioms restricted
#print axioms noninvertible
#print axioms not_left
#print axioms assemble_projection
#print axioms Palette.fiber
#print axioms Palette.induced
#print axioms Palette.selects
#print axioms Palette.selects_label
#print axioms Palette.fold_color
#print axioms Palette.fold_label
#print axioms Palette.moved
#print axioms Palette.full
#print axioms Palette.along_zero
#print axioms Palette.family
#print axioms Palette.inclusion
#print axioms Palette.comparisonFull
#print axioms Palette.comparison_surjective
#print axioms Palette.over
#print axioms Palette.canonical
#print axioms Classifying.isofibration
#print axioms Classifying.reedy
#print axioms Classifying.arity
#print axioms contrast
#print axioms Mapping.over_iff
#print axioms Mapping.determined
#print axioms Projections.operations
#print axioms Projections.project_app
#print axioms Projections.decomposition
#print axioms Projections.decomposition_π

open Lean in
run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`FinLifts).isPrefixOf env.header.moduleNames[idx.toNat]!
      then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations found in FinLifts"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in FinLifts."

/- Follow proofs, including opaque local declarations. -/
open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``cocartesian_iff,
      [``Reversal.edge_op, ``Reversal.iso, ``Reversal.transport,
       ``HigherToposTheory.isCartesianEdge_nerveMap_iff_isStronglyCartesian]),
    (``inert_lift,
      [``marked_iff, ``cocart, ``cocartesian_iff, ``universal, ``necessary, ``Allowed.tail]),
    (``everywhere,
      [``lifts, ``cocart, ``HigherToposTheory.isCocartesianFibration_iff_shared]),
    (``restricted, [``fold_not_inert, ``inert_edge]),
    (``not_left,
      [``rise, ``cocart, ``LeanFormalizations.Quasicategories.isCocartesianEdge_of_leftFibrations]),
    (``Palette.fiber, [``Palette.injective, ``Palette.lift, ``Palette.over_arrow]),
    (``Palette.lifts, [``lift, ``push_zero]),
    (``Palette.induced, [``lifts, ``cocart]),
    (``Palette.moved, [``RSTT.ClassifyingDiagram.FinGeometry.moved]),
    (``Palette.inclusion, [``Palette.zeroTuple,``Palette.along_zero]),
    (``Palette.compare, [``Palette.family,``Palette.along_seq,``Palette.unpackArrow]),
    (``Classifying.reedy, [``Classifying.isofibration,``Classifying.transport,
      ``Classifying.represents,``Classifying.bijective]),
    (``Classifying.arity, [``Palette.fiber,
      ``LeanFormalizations.CompleteSegalSpaces.coherentNerveAdjunction]),
    (``contrast, [``everywhere,``restricted,``not_left]),
    (``Mapping.over_iff, [``HigherToposTheory.ordinaryNerveRightMappingIso_naturality]),
    (``Projections.decomposition,
      [``Projections.limit, ``Projections.project_app, ``Mapping.post_app,
       ``Projections.operations, ``Projections.glue, ``Projections.forced,
       ``bound_iff, ``allowed_iff, ``cocart, ``Mapping.asProduct])]
  for (n, expected) in tests do
    let mut seen : NameSet := {}
    let mut todo := [n]
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      unless (`RSTT.FinLifts).isPrefixOf k do continue
      let some ci := env.find? k | continue
      let some v := ci.value? (allowOpaque := true) | continue
      todo := v.getUsedConstants.toList ++ todo
    for d in expected do
      unless seen.contains d do throwError "Proof of {n} no longer uses {d}"
    logInfo m!"Checked {expected.length} dependencies of {n}."
