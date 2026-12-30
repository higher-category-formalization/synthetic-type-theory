import GrothAction
import GrothSyntax.Bridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Simplicial.GrothAction

#print axioms targetName
#print axioms denotes
#print axioms Reading.reads
#print axioms run
#print axioms motion
#print axioms interpreted_run
#print axioms interpreted_weak
#print axioms original
#print axioms RSTT.Simplicial.GrothAction.diagram_weak

open Lean in
run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`GrothAction).isPrefixOf env.header.moduleNames[idx.toNat]!
      then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit."
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in GrothAction."

/- Inspect terms and types transitively, including opaque and private helpers.
Only the standard libraries and general Mathlib infrastructure are cut off. -/
open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``RSTT.Simplicial.GrothAction.diagram_weak, [
      ``original,``interpreted_weak,``comparison,``motion,``Reading.atOne,``Reading.reads,
      ``denotes,``targetName,``existsReading,
      ``RSTT.Simplicial.Split.Groth.evalTyped,
      ``RSTT.Simplicial.Split.Groth.transport,
      ``RSTT.Simplicial.Segal.Covariant.act,
      ``RSTT.Simplicial.Split.Open.sound,
      ``RSTT.Simplicial.DirectedUniverse.generic_left,
      ``RSTT.Simplicial.DiagramTransport.same_action,
      ``RSTT.Simplicial.DiagramTransport.Real.motion_weak,
      ``RSTT.Simplicial.DiagramTransport.Real.base_weak,
      ``RSTT.Simplicial.DirectedUniverse.Inverse.directed_univalence]),
    (``interpreted_run, [``interpreted,``value,``result,``RSTT.Simplicial.Split.Groth.evalTyped,
      ``RSTT.Simplicial.Segal.Covariant.act])]
  let forbidden := [
    ``RSTT.Simplicial.Split.Groth.Bridge.comparison,
    ``RSTT.Simplicial.SpaceBridge.inducedEvaluation,
    ``RSTT.Simplicial.DiagramTransport.diagram_weak,
    ``RSTT.Simplicial.DiagramTransport.Real.comparison,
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
    `RSTT.YonedaBridge.Pair.row_weak,
    `RSTT.YonedaBridge.Printed.value_isIso,
    `RSTT.YonedaBridge.covariantFullyFaithful]
  for d in forbidden do
    if d.isAtomic then throwError "Unqualified exclusion {d}"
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
