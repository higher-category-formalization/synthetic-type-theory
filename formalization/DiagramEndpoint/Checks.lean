import DiagramEndpoint
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.DiagramEndpoint HigherToposTheory LeanFormalizations.Quasicategories

#print axioms RSTT.DiagramEndpoint.value
#print axioms RSTT.DiagramEndpoint.cofinal
#print axioms RSTT.DiagramEndpoint.restrict
#print axioms RSTT.DiagramEndpoint.sections
#print axioms RSTT.DiagramEndpoint.sections_of_all

open Lean in
run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.DiagramEndpoint).isPrefixOf (privateToUserName n)
    then acc.push n else acc) (#[] : Array Name)
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in DiagramEndpoint."

/- Follow types and bodies, including opaque proofs and the private
helpers of the two external libraries. Stop at general infrastructure. -/
open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``RSTT.DiagramEndpoint.value, [``printedYonedaRightMappingToSections_value_comparison,
      `HigherToposTheory.originalRightMappingValueComparison_isIso,
      ``printedYonedaLiteralIdentityCylinder_eq,
      ``printedYonedaEvaluationLabel_identity,
      ``printedYonedaPrismAtIdentity_homotopic,
      `HigherToposTheory.originalCylinderChart_geometric,
      `HigherToposTheory.enrichedCylinderChart_geometric,
      `HigherToposTheory.modelEndpoint_enriched,
      `HigherToposTheory.pointedFiberToCylinder_inverse,
      `HigherToposTheory.liftedSpaceToCylinder_inverse]),
    (``RSTT.DiagramEndpoint.sections_of_all, [``RSTT.DiagramEndpoint.sections,
      ``RSTT.DiagramEndpoint.restrict, ``RSTT.DiagramEndpoint.cofinal,
      ``RSTT.YonedaBridge.Fixed.universal, ``printedYonedaStrictTargetFiberComparison_geometric,
      `LeanFormalizations.Quasicategories.factors_leftFibration_comparison])]
  let forbidden := [
    ``printedYonedaEmbedding_isFullyFaithful,
    ``printedYonedaRightMappingSpaceMap_geometric,
    ``printedYonedaRightMappingToSections_geometric,
    ``printedYonedaRightMappingToSections_geometric_of_literalIdentity,
    ``printedYonedaRightMappingToSections_geometric_of_identity_comparison,
    ``rlp_monomorphisms_printedYonedaSectionIdentityEvaluation,
    ``rlp_monomorphisms_printedYonedaIdentityEvaluation,
    ``rlp_monomorphisms_printedYonedaStrictSectionEvaluation,
    `HigherToposTheory.originalYoneda_fullyFaithful,
    `LeanFormalizations.Quasicategories.rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne,
    `LeanFormalizations.Quasicategories.rlp_monomorphisms_pointSectionEvaluation_of_rightAnodyne,
    `LeanFormalizations.Quasicategories.rlp_monomorphisms_pointOvercategorySectionEvaluation,
    `LeanFormalizations.Quasicategories.rlp_monomorphisms_pointUndercategorySectionEvaluation,
    `RSTT.YonedaBridge.Printed.value_isIso,
    `RSTT.YonedaBridge.covariantFullyFaithful]
  for (n, expected) in tests do
    let mut seen : NameSet := {}
    let mut userNames : NameSet := {}
    let mut todo := [n]
    let mut count : Nat := 0
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      let t := privateToUserName k
      userNames := userNames.insert t
      let some idx := env.getModuleIdxFor? k | continue
      let path := env.header.moduleNames[idx.toNat]!
      if [`Init, `Lean, `Std, `Mathlib, `Batteries].any (·.isPrefixOf path) then continue
      let some ci := env.find? k | continue
      count := count + 1
      todo := ci.type.getUsedConstants.toList ++ todo
      if let some v := ci.value? (allowOpaque := true) then
        todo := v.getUsedConstants.toList ++ todo
    for d in expected do
      unless userNames.contains d do throwError "Missing {d} in {n}"
    for d in forbidden do
      if userNames.contains d then throwError "Unexpected dependency of {n} on {d}"
    logInfo m!"Inspected {count} declarations under {n}, including {expected.length} required dependencies and {forbidden.length} exclusions."
