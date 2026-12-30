import HAComparison
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.HAComparison

#print axioms baseIso
#print axioms marking
#print axioms glue_unique
#print axioms isOperad
#print axioms all_transports
#print axioms fiber_power
#print axioms cocartesian_iff
#print axioms inclusion_isOperadMap
#print axioms inclusion_image_iff
#print axioms strict_in_image
#print axioms exists_operadMap_iff
#print axioms no_reverse
#print axioms exists_operadMap_between_iff
#print axioms Operations.comparison
#print axioms Operations.comparison_project
#print axioms Operations.decomposition_π

open Lean in
run_meta do
  let env ← getEnv
  let modules := [`HAComparison.Base, `HAComparison.Lifts, `HAComparison.Operads,
    `HAComparison.Fibers, `HAComparison.Inclusion, `HAComparison.Operations,
    `HAComparison.Labels]
  for mod in modules do
    unless env.header.moduleNames.contains mod do throwError "Missing import {mod}"
  let localDecl := fun n => match env.getModuleIdxFor? n with
    | none => false
    | some i => (`HAComparison).isPrefixOf env.header.moduleNames[i.toNat]!
  let names := env.constants.fold (fun acc n _ =>
    if localDecl n then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in HAComparison."

  -- Traverse the local proofs up to the imported interfaces. Check that
  -- each comparison actually uses the corresponding library construction.
  let tests := [
    (``marking, [``RSTT.FinLifts.marked_iff, ``RSTT.FinLifts.cocartesian_iff, ``encode_inert]),
    (``isOperad, [``HigherAlgebra.Operad.isInfinityOperad_nerveMap,
      ``RSTT.FinLifts.Projections.operations, ``RSTT.FinLifts.assemble_projection,
      ``RSTT.FinLifts.universal, ``encode_projection]),
    (``cocartesian_iff, [``baseIso, ``RSTT.FinLifts.everywhere, ``RSTT.FinLifts.restricted]),
    (``fiber_power, [``isOperad, ``inert_transport, ``all_transports,
      ``HigherAlgebra.Operad.hasSegalObjects_iff_forall_categoricalEquivalences]),
    (``inclusion_isOperadMap, [``enlarge_inert_iff, ``inert_edge_iff]),
    (``inclusion_image_iff, [``operationEquiv, ``in_image_iff]),
    (``no_reverse, [``forced_permission, ``RSTT.FinLifts.fold_not_inert]),
    (``exists_operadMap_between_iff, [``forced_permission, ``push_labels, ``relabel_inert_iff,
      ``HigherAlgebra.Operad.IsOperadMap.comp]),
    (``Operations.comparison_project, [``Operations.read_project,
      ``HigherAlgebra.Quasicategory.mappingSpaceOverPostcompose,
      ``LeanFormalizations.Quasicategories.rightMappingSpacePostcompose_triangle,
      ``RSTT.FinLifts.Mapping.determined, ``RSTT.FinLifts.Projections.project_app]),
    (``Operations.decomposition_π, [``Operations.read_project, ``RSTT.FinLifts.Mapping.asProduct,
      ``RSTT.FinLifts.Projections.operations])]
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
