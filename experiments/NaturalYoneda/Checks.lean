import NaturalYoneda
import FlatCore
import Lean.Util.CollectAxioms
import Lean.Elab.Command

#print axioms RSTT.Corepresentation.component
#print axioms RSTT.Corepresentation.fiberwise
#print axioms RSTT.Corepresentation.corepresentable
#print axioms RSTT.BiEvaluation.weak
#print axioms RSTT.BiEvaluation.representable_weak
#print axioms RSTT.BiEvaluation.evaluate_eq_point
#print axioms RSTT.BiEvaluation.coefficient_eq_point
#print axioms RSTT.BiEvaluation.point_weak
#print axioms RSTT.GrothCoefficient.yoneda_naturality
#print axioms RSTT.GrothRepresentable.identity_triangle
#print axioms RSTT.Simplicial.GrothPoint.yoneda_vertex
#print axioms RSTT.Simplicial.GrothUnit.comparison
#print axioms RSTT.Simplicial.Segal.Yoneda.Coefficient.evaluationComposite
#print axioms RSTT.Simplicial.Segal.Yoneda.Coefficient.yonedaComposite
#print axioms RSTT.Simplicial.DirectedUniverse.Modal.FlatCore.liftsEquiv
#print axioms RSTT.Simplicial.DirectedUniverse.Modal.FlatCore.coassoc

open Lean in
run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`NaturalYoneda).isPrefixOf env.header.moduleNames[idx.toNat]!
      then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit."
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations."

open HigherToposTheory LeanFormalizations.Quasicategories
/- Follow types and bodies, including opaque proofs and the private
helpers of the two external libraries. Stop at general infrastructure. -/
open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``RSTT.Density.printed, [`RSTT.Corepresentation.corepresentable,
      `RSTT.BiEvaluation.point_weak, `RSTT.TwistedTransfer.Recovery.fullyFaithful]),
    (``RSTT.Density.classified, [`RSTT.Corepresentation.corepresentable,
      `RSTT.BiEvaluation.point_weak, `RSTT.TwistedTransfer.fullyFaithful]),
    (``RSTT.FreeCocompletion.classified, [`RSTT.FreeCocompletion.kan,
      `RSTT.Density.printed, `RSTT.TwistedTransfer.natural,
      `HigherToposTheory.PresheafUniversalProperty.categoricalEquivalences_restriction_of_pointwiseLeftKan,
      `HigherToposTheory.PresheafUniversalProperty.hasPointwiseExtensions_printedYonedaRepresentables,
      `HigherToposTheory.PresheafUniversalProperty.preservesSmallColimits_of_isPointwiseLeftKan]),

    (``RSTT.Corepresentation.corepresentable, [`RSTT.Corepresentation.fiberwise,
      `RSTT.Corepresentation.Match.agrees, `RSTT.Corepresentation.point_motion,
      `RSTT.BiEvaluation.point_weak, `RSTT.BiEvaluation.weak, `RSTT.HorizontalSections.over,
      `RSTT.Simplicial.GrothAction.original, `RSTT.Simplicial.Split.External.Native.yonedaWeak]),
    (``RSTT.BiEvaluation.weak, [`RSTT.BiEvaluation.sections_weak,
      `RSTT.BiEvaluation.identity_weak,
      `RSTT.HorizontalSections.over,
      `RSTT.DiagramEndpoint.cofinal,
      `RSTT.Simplicial.GrothAction.diagram_weak,
      `RSTT.Simplicial.GrothAction.original,
      `RSTT.Simplicial.Split.Groth.transport,
      `RSTT.Simplicial.Split.External.Native.yonedaWeak])]
  let forbidden := [`HigherToposTheory.isColimitDiagram_printedYonedaDensityCone,
    `HigherToposTheory.isColimitDiagram_printedYonedaRepresentableCone,
    `HigherToposTheory.areHomotopic_presheafYonedaRestriction,
    `HigherToposTheory.PresheafUniversalProperty.categoricalEquivalences_yonedaRestriction,
    `HigherToposTheory.printedYonedaEvaluation_corepresentable,
    `RSTT.YonedaBridge.faithful, `RSTT.YonedaBridge.Printed.classify,
    `RSTT.YonedaBridge.Pair.verticalEquivalence, `RSTT.YonedaBridge.Pair.output,
    `HigherToposTheory.printedYonedaEmbedding_isFullyFaithful,
    `HigherToposTheory.printedYonedaRightMappingSpaceMap_geometric,
    `HigherToposTheory.printedYonedaRightMappingToSections_geometric,
    `HigherToposTheory.printedYonedaRightMappingToSections_geometric_of_literalIdentity,
    `HigherToposTheory.printedYonedaRightMappingToSections_geometric_of_identity_comparison,
    `HigherToposTheory.rlp_monomorphisms_printedYonedaSectionIdentityEvaluation,
    `HigherToposTheory.rlp_monomorphisms_printedYonedaIdentityEvaluation,
    `HigherToposTheory.rlp_monomorphisms_printedYonedaStrictSectionEvaluation,
    `HigherToposTheory.originalYoneda_fullyFaithful,
    `LeanFormalizations.Quasicategories.rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne,
    `LeanFormalizations.Quasicategories.rlp_monomorphisms_pointSectionEvaluation_of_rightAnodyne,
    `LeanFormalizations.Quasicategories.rlp_monomorphisms_pointOvercategorySectionEvaluation,
    `LeanFormalizations.Quasicategories.rlp_monomorphisms_pointUndercategorySectionEvaluation,
    `LeanFormalizations.Quasicategories.rlp_monomorphisms_representableLeftMapEvaluation,
    `RSTT.Simplicial.DiagramTransport.diagram_weak,
    `RSTT.Simplicial.DiagramTransport.Real.comparison,
    `RSTT.Simplicial.Split.Groth.Bridge.comparison,
    `RSTT.Simplicial.SpaceBridge.inducedEvaluation,
    `RSTT.YonedaBridge.Pair.row_weak,
    `RSTT.YonedaBridge.Printed.value_isIso,
    `RSTT.YonedaBridge.covariantFullyFaithful]
  for d in forbidden do
    if d.isAtomic then throwError "Unqualified exclusion {d}"
  -- External slice geometry uses the dual point-overcategory test.
  -- The reverse Kan implication and extension existence have further
  -- external dependencies, tracked separately from the new density proof.
  let overTests := [`LeanFormalizations.Quasicategories.rlp_monomorphisms_pointSectionEvaluation_of_rightAnodyne,
    `LeanFormalizations.Quasicategories.rlp_monomorphisms_pointOvercategorySectionEvaluation]
  let reverseTests := [`HigherToposTheory.printedYonedaEvaluation_corepresentable,
    `HigherToposTheory.printedYonedaEmbedding_isFullyFaithful]
  for (n, expected) in tests do
    let external :=
      if n == ``RSTT.FreeCocompletion.classified then overTests ++ reverseTests
      else if (`RSTT.Density).isPrefixOf n then overTests
      else []
    let forbidden := forbidden.filter (fun d => !external.contains d)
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
      if (env.getModuleIdxFor? k).isNone then continue
      let idx := (env.getModuleIdxFor? k).get!
      let path := env.header.moduleNames[idx.toNat]!
      if [`Init, `Lean, `Std, `Mathlib, `Batteries].any (·.isPrefixOf path) then continue
      if (env.find? k).isNone then continue
      let ci := (env.find? k).get!
      count := count + 1
      todo := ci.type.getUsedConstants.toList ++ todo
      if let some v := ci.value? (allowOpaque := true) then
        todo := v.getUsedConstants.toList ++ todo
    for d in expected do
      unless userNames.contains d do throwError "Missing {d} in {n}"
    for d in forbidden do
      if userNames.contains d then throwError "Unexpected dependency of {n} on {d}"
    logInfo m!"Inspected {count} declarations under {n}, including {expected.length} required dependencies and {forbidden.length} exclusions."

#print axioms RSTT.NaturalYoneda.curried
#print axioms RSTT.NaturalYoneda.both
#print axioms RSTT.NaturalYoneda.naturalEvaluation

open Lean in
run_meta do
  let env ← getEnv
  let n := ``RSTT.NaturalYoneda.naturalEvaluation
  let expected := [`RSTT.NaturalYoneda.both, `RSTT.TwistedTransfer.natural,
    `RSTT.TwistedTransfer.realizes, `HigherToposTheory.areHomotopic_presheafYonedaRestriction]
  let mut seen : NameSet := {}
  let mut todo := [n]
  while let k :: rest := todo do
    todo := rest
    if seen.contains k then continue
    seen := seen.insert k
    if (env.getModuleIdxFor? k).isNone then continue
    let idx := (env.getModuleIdxFor? k).get!
    let path := env.header.moduleNames[idx.toNat]!
    if [`Init, `Lean, `Std, `Mathlib, `Batteries].any (·.isPrefixOf path) then continue
    if (env.find? k).isNone then continue
    let ci := (env.find? k).get!
    todo := ci.type.getUsedConstants.toList ++ todo
    if let some v := ci.value? (allowOpaque := true) then
      todo := v.getUsedConstants.toList ++ todo
  for d in expected do
    unless seen.contains d do throwError "Missing {d} in {n}"
  logInfo m!"Verified {expected.length} classification and HCFP dependencies of {n}."

#print axioms RSTT.Density.printed
#print axioms RSTT.Density.classified
#print axioms RSTT.FreeCocompletion.kan
#print axioms RSTT.FreeCocompletion.classified
