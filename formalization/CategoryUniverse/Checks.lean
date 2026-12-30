import CategoryUniverse
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.CategoryUniverse

#print axioms Interval.directed
#print axioms Interval.univalent
#print axioms Interval.transport
#print axioms Elements.comparison
#print axioms Elements.push
#print axioms Elements.size
#print axioms Diagrams.equivalence
#print axioms Diagrams.classification
#print axioms Diagrams.total_comparison
#print axioms Diagrams.changeChoices_over
#print axioms Diagrams.changeChoices_source
#print axioms Diagrams.changeChoices_path
#print axioms Diagrams.rowChoices_iff
#print axioms Diagrams.toLifts_weak
#print axioms Diagrams.rowFiber_iff
#print axioms Diagrams.rowFiber_contractible
#print axioms Diagrams.toAll_natural
#print axioms Diagrams.code_iff
#print axioms Diagrams.code_unique
#print axioms Diagrams.code_substitute
#print axioms Diagrams.code_reindex
#print axioms Diagrams.familyCode_iff
#print axioms Reflection.tiny
#print axioms Reflection.extend_terms
#print axioms Intrinsic.rezk
#print axioms Intrinsic.tiny
#print axioms Intrinsic.equivalence
#print axioms Language.total
#print axioms Language.every
#print axioms Interval.computes_edge
#print axioms Elements.local_test
#print axioms Reflection.arbitrary
#print axioms Diagrams.evaluates
#print axioms Diagrams.inverse
#print axioms Intrinsic.realizes
#print axioms RSTT.ModalSTT.Categories.change
#print axioms RSTT.ModalSTT.Categories.regular

#print axioms Mapping.to_slice
#print axioms Mapping.agreement
#print axioms Mapping.reedy_equivalence
#print axioms Encoding.atCat
#print axioms Encoding.atFamily
#print axioms Encoding.application
#print axioms Encoding.every
#print axioms RSTT.ModalSTT.OrdinaryCat.regular
#print axioms Encoding.sections
#print axioms Elements.change
#print axioms Elements.comparison_natural
#print axioms Elements.groth_pullback
#print axioms Diagrams.transfer_natural
#print axioms ReedyTotal.output_comparison
#print axioms ReedyTotal.transfers
#print axioms ReedyTotal.decodes
#print axioms Sieve.factor
#print axioms Sieve.exists_classifier
#print axioms SmallCodes.retract
#print axioms SmallCodes.same
#print axioms OrdinaryFamilies.refines_tiny
#print axioms OrdinaryFamilies.classification
#print axioms OrdinaryFamilies.classified_iff
#print axioms OrdinaryFamilies.comparison_iff
#print axioms OrdinaryFamilies.unique
#print axioms OrdinaryFamilies.reflects
#print axioms OrdinaryFamilies.read_path
#print axioms Detect.levelwise_iff
#print axioms extension_contractible
#print axioms extendRowOver_reedy
#print axioms Diagrams.marked_natural
#print axioms OrdinaryFamilies.criterion
#print axioms OrdinaryFamilies.fixed
#print axioms OrdinaryFamilies.determines
#print axioms OrdinaryFamilies.stable

#print axioms SpaceTransfer.natural
#print axioms SpaceTransfer.yoneda

#print axioms Intrinsic.internal
#print axioms Intrinsic.criterion
#print axioms Intrinsic.determines
#print axioms Intrinsic.terms

open Lean in
run_meta do
  let env ← getEnv
  let localDecl := fun n => match env.getModuleIdxFor? n with
    | none => false
    | some i => (`CategoryUniverse).isPrefixOf env.header.moduleNames[i.toNat]!
  let names := env.constants.fold (fun acc n _ =>
    if localDecl n then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in CategoryUniverse."
  let tests : List (Name × List Name × List Name) := [
    (``Intrinsic.internal, [``Intrinsic.realizes, ``Detect.levelwise,
      ``RSTT.FlatCriterion.Internal.equivalent_iff], []),
    (``Intrinsic.criterion, [``Intrinsic.roundtrip, ``Intrinsic.read_back,
      ``OrdinaryFamilies.criterion, ``OrdinaryFamilies.determines], []),
    (``Intrinsic.determines, [``OrdinaryFamilies.determines, ``Intrinsic.read_name], []),
    (``SpaceTransfer.natural, [``SpaceTransfer.post,
      ``RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel.Diagrams.Internal.transfer,
      ``RSTT.FlatCriterion.Internal.equivalent_iff], []),
    (``SpaceTransfer.yoneda, [``SpaceTransfer.sections,
      ``RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel.Diagrams.Yoneda.equivalence,
      ``RSTT.FlatCriterion.Internal.equivalent_iff], []),
    (``OrdinaryFamilies.criterion, [``Stability.total, ``Stability.of_weak,
      ``OrdinaryFamilies.isoInner, ``OrdinaryFamilies.path_iff,
      ``OrdinaryFamilies.classification], []),
    (``OrdinaryFamilies.fixed, [``OrdinaryFamilies.criterion,
      ``OrdinaryFamilies.comparison_iff], []),
    (``OrdinaryFamilies.stable, [``OrdinaryFamilies.criterion,
      ``OrdinaryFamilies.reindex], []),
    (``OrdinaryFamilies.classification, [``OrdinaryFamilies.refines_tiny,
      ``OrdinaryFamilies.internal_iff, ``Detect.levelwise, ``Detect.row,
      ``cocartesian_transfer, ``extendRowOver], []),
    (``OrdinaryFamilies.classified_iff, [``OrdinaryFamilies.path,
      ``OrdinaryFamilies.read_path, ``OrdinaryFamilies.classification], []),
    (``OrdinaryFamilies.read_path, [``OrdinaryFamilies.transposePath_ev,
      ``RSTT.Simplicial.UniverseExtension.Maps.idToEquiv_over,
      ``RSTT.Simplicial.UniverseExtension.Maps.detects_witness], []),
    (``OrdinaryFamilies.unique, [``OrdinaryFamilies.comparison_iff,
      ``OrdinaryFamilies.reflects, ``RSTT.Grothendieck.HornLifts.preserves_iff], []),
    (``Diagrams.marked_natural, [``Diagrams.transfer_natural,
      ``RSTT.Grothendieck.Straightening.marked_reindex], []),
    (``Diagrams.rowChoices_iff, [``Diagrams.changeChoices_over,
      ``RSTT.Grothendieck.HornLifts.Diagrams.choicesOver_iff], []),
    (``Diagrams.toLifts_weak, [``Diagrams.changeChoices,
      ``RSTT.Grothendieck.HornLifts.Diagrams.path_iso,
      ``RSTT.Grothendieck.HornLifts.Diagrams.compareFibers_weak], []),
    (``Diagrams.rowFiber_contractible, [``Diagrams.row_factor,
      ``RSTT.Grothendieck.HornLifts.Diagrams.comparison_contractible], []),
    (``Diagrams.toAll_natural, [``Diagrams.marked_natural,
      ``RSTT.Grothendieck.HornLifts.Diagrams.pullback_marked], []),
    (``Diagrams.code_iff, [``Diagrams.evaluates,
      ``RSTT.Grothendieck.HornLifts.Diagrams.represents_iff], []),
    (``Diagrams.code_reindex, [``Diagrams.comparison_natural,
      ``RSTT.Grothendieck.HornLifts.Diagrams.Represents.reindex], []),
    (``Diagrams.familyCode_iff, [``Diagrams.rowChoices_iff, ``Diagrams.readCode_toAll,
      ``Diagrams.evaluates, ``RSTT.Grothendieck.HornLifts.Diagrams.selected_step,
      ``HigherToposTheory.SimplicialMappingPath.path_initial], []),
    (``extension_contractible, [``extendRowOver_trivial, ``extendRowOver_rlp,
      ``counit_pushout_lifts], []),
    (``Detect.levelwise_iff, [``Detect.levelwise, ``Detect.row, ``Detect.columns], []),
    (``Sieve.factor, [``Sieve.generic, ``Sieve.descend], [``Sieve.classifier]),
    (``Sieve.exists_classifier, [``Sieve.point_small, ``Sieve.slot_small,
      ``RSTT.Grothendieck.HornLifts.large_iff], []),
    (``SmallCodes.retract, [``SmallCodes.square, ``SmallCodes.slots,
      ``HigherToposTheory.small_ambientUniversalPullback, ``Sieve.classified], []),
    (``SmallCodes.same, [``SmallCodes.unchanged, ``SmallCodes.retract], []),
    (``OrdinaryFamilies.refines_tiny, [``OrdinaryFamilies.square, ``Sieve.factor,
      ``TinyInterval.Derived.Selection.criterion, ``Sieve.classified, ``extendRow], []),
    (``ReedyTotal.output_comparison, [``ReedyTotal.preserves, ``ReedyTotal.compare,
      ``RSTT.Grothendieck.Straightening.result_classifies,
      ``RSTT.Grothendieck.HornLifts.nerve_square], []),
    (``ReedyTotal.decodes, [``ReedyTotal.read_point, ``ReedyTotal.preserves,
      ``RSTT.FlatCriterion.Internal.equivalent_iff], []),
    (``Elements.comparison_natural, [``Elements.over, ``Elements.commutes, ``Elements.groth,
      ``Elements.substitute], []),
    (``Diagrams.transfer_natural, [``Diagrams.comparison_natural, ``Diagrams.evaluates,
      ``RSTT.Grothendieck.Straightening.reindex_unstraighten], []),
    (``Mapping.to_slice, [``Mapping.rectifyHom_weak, ``Mapping.identifies,
      ``RSTT.Grothendieck.Straightening.Enriched.mapping_weak], []),
    (``Mapping.agreement, [``Mapping.identifies, ``Mapping.action_eq,
      ``HigherToposTheory.homToRightMappingSpace_naturality], []),
    (``Encoding.application, [``Encoding.atCat, ``Encoding.atFamily, ``Encoding.beta,
      ``RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel.atU], []),
    (``Encoding.sections, [``Encoding.elements, ``Encoding.represent, ``Encoding.categories], []),
    (``RSTT.ModalSTT.OrdinaryCat.apply, [``RSTT.ModalSTT.OrdinaryCat.typed,
      ``RSTT.ModalSTT.OrdinaryCat.decoded], [``RSTT.ModalSTT.Categories.Theory]),
    (``Interval.directed, [``Interval.weak,
      ``Interval.univalent,
      ``Interval.space,
      ``Interval.raise_space,
      ``Interval.comparison,
      ``extendRow,
      ``RSTT.FlatCriterion.Internal.equivalent_iff], []),
    (``Interval.univalent, [``directed_univalence,
      ``toCore_weak,
      ``faithful,
      ``restrict_rlp,
      ``HigherToposTheory.rightMappingSpaceToCylinderMappingFiber_geometricWeakEquivalence], []),
    (``Interval.transport, [``Interval.beta,
      ``RSTT.Grothendieck.HornLifts.universal_transport,
      ``HigherToposTheory.catInfinity.rightMappingSpaceEdgeEquiv_coreToRightMappingSpace], []),
    (``Elements.comparison, [``Elements.square,
      ``Elements.reedy_square,
      ``RSTT.Simplicial.Transfer.Reedy.context,
      ``RSTT.Grothendieck.HornLifts.universal_square], []),
    (``Elements.push, [``Elements.classified,
      ``Elements.square,
      ``RSTT.Grothendieck.HornLifts.transport], []),
    (``Elements.size, [``Elements.names,
      ``RSTT.Grothendieck.HornLifts.large_iff], []),
    (``Diagrams.equivalence, [``Diagrams.comparison,
      ``Diagrams.ev,
      ``RSTT.Grothendieck.Straightening.unstraighten_equivalence], []),
    (``Diagrams.classification, [``Diagrams.weak,
      ``Diagrams.equivalence,
      ``extendRow,
      ``RSTT.FlatCriterion.Internal.equivalent_iff], []),
    (``Diagrams.total_comparison, [``Diagrams.internal_classification,
      ``RSTT.Grothendieck.Straightening.result_classifies,
      ``RSTT.Grothendieck.HornLifts.between_equivalence], []),
    (``Reflection.tiny, [``TinyInterval.Derived.Selection.criterion,
      ``Selection.classifies,
      ``Selection.represents], []),
    (``Reflection.extend_terms, [``TinyInterval.Derived.Resolution.lift,
      ``Elements.relative], []),
    (``Intrinsic.rezk, [``Intrinsic.complete,
      ``RSTT.Grothendieck.Straightening.cocart_quasicategory], [``HigherToposTheory.catInfinity]),
    (``Intrinsic.tiny, [``Reflection.tiny,
      ``Intrinsic.exists_name,
      ``Intrinsic.comparison], []),
    (``Intrinsic.equivalence, [``Intrinsic.comparison,
      ``RSTT.Grothendieck.Straightening.unstraighten_equivalence], []),
    (``Language.total, [``Language.computes,
      ``Elements.over,
      ``Elements.square], []),
    (``Language.every, [``Language.models,
      ``RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.sound], [])]
  for (n, required, forbidden) in tests do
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
    for d in forbidden do
      if seen.contains d then throwError "Unexpected dependency of {n} on {d}"
  logInfo m!"Verified {tests.length} proof dependency tests."
