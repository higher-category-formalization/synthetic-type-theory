import TwistedHCFP
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.TwistedTransfer
#print axioms classifiedByHom
#print axioms homAgreement
#print axioms representable
#print axioms horizontalRealizes
#print axioms horizontalHom
#print axioms horizontalRepresentable
#print axioms Total.chart
#print axioms Total.unstraighten
#print axioms Total.decoded
#print axioms Total.subdivision
#print axioms Laws.diagram
#print axioms Laws.parameter
#print axioms Laws.restrict_action
#print axioms Laws.unit_action
#print axioms Laws.diagram_triangle
#print axioms Examples.forward
#print axioms Examples.loops
#print axioms Examples.orderTwo
#print axioms Recovery.induced
#print axioms Recovery.fullyFaithful
#print axioms natural
#print axioms fullyFaithful
#print axioms covariantFF
#print axioms Mapping.atIdentity
#print axioms Family.realized
#print axioms Examples.classifier
#print axioms Examples.finitePointed
#print axioms Examples.finiteSkeleton
#print axioms Examples.groupoidal
#print axioms Examples.spacesHom

noncomputable section
open HigherToposTheory
example (A : SSet) [A.Quasicategory] :
    SimplicialMap.IsFullyFaithful (yoneda A) :=
  fullyFaithful A

open CategoryTheory RSTT.Simplicial.SpaceBridge
universe u
example {T : SSet.{u+1}} (F : T ⟶ spaces.{u}) :
    (Over.pullback (F ≫ encodeSpaces)).obj (Over.mk Total.projection) ≅ spec F :=
  Total.unstraighten F
end

open Lean in
run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`TwistedHCFP).isPrefixOf env.header.moduleNames[idx.toNat]!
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
    (``RSTT.TwistedTransfer.fullyFaithful, [`HigherToposTheory.WeakExponentialLimit.twistedProjection_classifiedByPrintedYoneda,
      `RSTT.TwistedTransfer.classifiedByHom,
      `RSTT.TwistedTransfer.homAgreement,
      `RSTT.TwistedTransfer.homCode,
      `RSTT.TwistedTransfer.Recovery.induced,
      `RSTT.DiagramEndpoint.value,
      `RSTT.DiagramEndpoint.restrict,
      `RSTT.Simplicial.GrothAction.diagram_weak,
      `RSTT.Simplicial.Split.Groth.transport,
      `RSTT.Simplicial.GrothAction.original,
      `RSTT.Simplicial.GrothAction.Reading.reads,
      `RSTT.Simplicial.Split.Groth.evalTyped,
      `RSTT.Simplicial.DiagramTransport.Real.motion_weak,
      `RSTT.Simplicial.DirectedUniverse.Inverse.directed_univalence,
      `RSTT.HorizontalSections.identity,
      `RSTT.Simplicial.Split.External.Native.yonedaWeak,
      `RSTT.Simplicial.Split.External.Native.arrow]),
    (``RSTT.TwistedTransfer.Family.realized, [`RSTT.TwistedTransfer.Family.transfer,
      `RSTT.TwistedTransfer.Family.unique,
      `RSTT.TwistedTransfer.Mapping.inverse,
      `RSTT.TwistedTransfer.natural,
      `RSTT.TwistedTransfer.Mapping.induced,
      `RSTT.YonedaBridge.Pair.Family.parametric,
      `RSTT.HorizontalSections.join,
      `RSTT.HorizontalSections.identity,
      `RSTT.DiagramEndpoint.value,
      `RSTT.Simplicial.GrothAction.diagram_weak,
      `RSTT.Simplicial.Split.Groth.transport,
      `RSTT.Simplicial.Split.External.Native.yonedaWeak])]
  let forbidden := [`RSTT.YonedaBridge.faithful, `RSTT.YonedaBridge.Printed.classify, `RSTT.YonedaBridge.Pair.verticalEquivalence, `RSTT.YonedaBridge.Pair.output,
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
