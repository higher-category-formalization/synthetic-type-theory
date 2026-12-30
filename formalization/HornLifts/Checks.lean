import HornLifts
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Grothendieck.HornLifts

#print axioms Input.pairs
#print axioms pathTest_iff
#print axioms families
#print axioms coherent_iff
#print axioms choices_trivial
#print axioms represented
#print axioms edges
#print axioms MapOver.action_equivalence
#print axioms Presents.realize
#print axioms large_iff
#print axioms recover_iff
#print axioms unique
#print axioms recover_choices
#print axioms universal_relative
#print axioms universal_row_local
#print axioms universal_recover
#print axioms compare_reindexed
#print axioms universal_transport
#print axioms pullback_transport
#print axioms output_classifies
#print axioms output_present
#print axioms output_pullback
#print axioms output_recover
#print axioms output_transport
#print axioms Higher.forget_fibration
#print axioms Higher.restrict_iff
#print axioms Higher.sections_iff
#print axioms Diagrams.diagram_iff
#print axioms Diagrams.compare_iso
#print axioms Diagrams.map_range

#print axioms Diagrams.include_pair
#print axioms Diagrams.vertical_isIso
#print axioms Diagrams.geometric_lift
#print axioms Diagrams.diagrams_iff
#print axioms Diagrams.Interval.nonfull
#print axioms Diagrams.preserving_quasicategory
#print axioms Diagrams.unrestricted_quasicategory
#print axioms Diagrams.wide_iff
#print axioms Diagrams.wide_bijective
#print axioms Diagrams.Interval.proper
#print axioms Diagrams.comparison_on_families
#print axioms Diagrams.marked_lift
#print axioms Diagrams.on_vertex
#print axioms Diagrams.inverse
#print axioms Diagrams.pullback_unstraighten
#print axioms Diagrams.pullback_straighten
#print axioms Diagrams.classifyDiagrams_equiv
#print axioms Diagrams.classifyDiagrams_forget
#print axioms Diagrams.represents_iff
#print axioms Diagrams.Represents.reindex
#print axioms Diagrams.Represents.unique

#print axioms Diagrams.carries_equivalence
#print axioms Diagrams.core_iso
#print axioms Diagrams.carries_triangle
#print axioms Diagrams.parameter_iff
#print axioms Diagrams.selected_edge_iff
#print axioms Diagrams.selected_components
#print axioms Diagrams.selected_fibration
#print axioms Diagrams.selected_range
#print axioms Diagrams.selectedIso_ι
#print axioms Diagrams.path_iso
#print axioms Diagrams.core_factor
#print axioms Diagrams.choicesOver_iff
#print axioms Diagrams.fiber_nonempty_iff
#print axioms Diagrams.fiber_contractible
#print axioms Diagrams.classifier_fibers
#print axioms Diagrams.pointed_fiber
#print axioms Diagrams.ambient_fiber
#print axioms Diagrams.restricted_fiber

#print axioms Diagrams.restriction_factor
#print axioms Diagrams.liftsOver_iff
#print axioms Diagrams.liftFiber_contractible
#print axioms Diagrams.liftFiber_iff
#print axioms Diagrams.compareFibers_path
#print axioms Diagrams.compareFibers_source
#print axioms Diagrams.compareFibers_over
#print axioms Diagrams.compareFibers_weak

open Lean in
run_meta do
  let env ← getEnv
  let localDecl := fun n => match env.getModuleIdxFor? n with
    | none => false
    | some i => (`HornLifts).isPrefixOf env.header.moduleNames[i.toNat]!
  let names := env.constants.fold (fun acc n _ =>
    if localDecl n then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in HornLifts."
  let tests := [
    (``pathTest_iff, [``Input.trivial_iff, ``Data.reflexive_normalize, ``strict_iff,
      ``inner_trivial, ``HigherToposTheory.trivialKanFibrations_of_isRightFibration_of_contractibleFibers],
      [``RSTT.Grothendieck.criterion]),
    (``families, [``comparison, ``local_iff, ``pathTest_iff,
      ``RSTT.Grothendieck.Dual.LocalLifts.families], [``coherent_iff]),
    (``coherent_iff, [``cleavages, ``comparison, ``RSTT.Grothendieck.coherent_iff], []),
    (``Higher.sections_iff, [``Higher.image_iff, ``Higher.mixed, ``local_iff, ``preserves_iff,
      ``HigherToposTheory.IsCartesianFibration.isCartesianEdge_first_iff_long], []),
    (``Higher.restrict_iff, [``Higher.forget_fibration, ``Higher.image_iff,
      ``HigherToposTheory.MarkedSSet.fibration_sharpMapOverPrecomp_natural], []),
    (``Diagrams.diagram_iff, [``Diagrams.raw_comp, ``Diagrams.lift_iff,
      ``HigherToposTheory.IsSimplicialSubcategoryData.simplicialSubcategoryNerveIso], []),
    (``Diagrams.map_range, [``Diagrams.raw_ev, ``Higher.image_iff,
      ``Diagrams.all_vertical, ``HigherToposTheory.IsCartesianFibration.isCartesianEdge_comp_of_comp_eq_const], []),
    (``Diagrams.geometric_lift, [``Diagrams.include_pair, ``Diagrams.eval_include,
      ``Diagrams.vertical_isIso, ``Diagrams.map_range, ``Diagrams.diagram_iff], []),
    (``Diagrams.diagrams_iff, [``Diagrams.diagram_iff, ``Diagrams.liftThrough], []),
    (``Diagrams.Interval.nonfull, [``Diagrams.Interval.diagonal, ``Diagrams.arbitrary,
      ``Diagrams.diagram_iff, ``Higher.local_cart], []),
    (``Diagrams.preserving_quasicategory, [``Diagrams.geometric_hom_kan,
      ``Diagrams.vertical_isIso], []),
    (``Diagrams.unrestricted_quasicategory, [``Diagrams.compare_iso, ``Diagrams.unrestricted_hom_kan], []),
    (``Diagrams.wide_iff, [``Diagrams.unrestricted_vertices, ``Diagrams.diagram_iff], []),
    (``Diagrams.Interval.proper, [``Diagrams.Interval.allSectionEdge_eq,
      ``Diagrams.Interval.diagonal, ``Diagrams.wide_eq], []),
    (``Diagrams.marked_lift, [``Diagrams.mark_isIso, ``Diagrams.vertical_isIso,
      ``Diagrams.diagram_iff], []),
    (``Diagrams.on_vertex, [``Diagrams.comparison_on_families, ``Diagrams.vertical_isIso], []),
    (``Diagrams.classifyDiagrams_equiv, [``Diagrams.unstraighten_equiv,
      ``RSTT.Grothendieck.Straightening.unstraighten_equivalence,
      ``HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.functorSimplicialSet_postcomp], []),
    (``Diagrams.represents_iff, [``Diagrams.diagram_iff, ``Diagrams.inverse,
      ``RSTT.Grothendieck.Straightening.straightening_equivalence], []),
    (``Diagrams.Represents.reindex, [``Diagrams.pullback_unstraighten,
      ``RSTT.Grothendieck.Straightening.marked_unstraighten], []),
    (``Diagrams.core_iso, [``Diagrams.kan_lift, ``Diagrams.carries_inverse,
      ``Diagrams.cylinder, ``Diagrams.inverse_triangle, ``Diagrams.raw_ev,
      ``HigherToposTheory.isCartesianEdge_comp_of_coherentInverse], []),
    (``Diagrams.parameter_iff, [``Diagrams.product_edges, ``Diagrams.carries_triangle,
      ``Diagrams.carries_path, ``Higher.forget_fibration,
      ``HigherToposTheory.liftEndpointInComponent, ``Diagrams.kan_lift], []),
    (``Diagrams.selected_edge_iff, [``Diagrams.transport, ``Diagrams.good_vertical,
      ``Diagrams.Good.comp, ``Diagrams.walk_back], []),
    (``Diagrams.selected_fibration, [``Diagrams.selected_edge_iff,
      ``LeanFormalizations.Quasicategories.componentSubcomplex_fibration], []),
    (``Diagrams.selected_range, [``Diagrams.selected_iff,
      ``Diagrams.selectedKan, ``Diagrams.parameter_iff, ``Diagrams.diagramOf_app], []),
    (``Diagrams.liftFiber_contractible, [``Diagrams.restriction_factor,
      ``Diagrams.comparison_contractible, ``Diagrams.selected_fibration, ``Diagrams.path_iso],
      [``Diagrams.core_factor]),
    (``Diagrams.liftsOver_iff, [``Diagrams.restriction_factor, ``Diagrams.family_criterion], []),
    (``Diagrams.choicesOver_iff, [``Diagrams.core_factor, ``Diagrams.family_criterion], []),
    (``Diagrams.compareFibers_weak, [``Diagrams.restriction_factor, ``Diagrams.core_factor,
      ``Diagrams.compare_pullback, ``Diagrams.compare_strict, ``Diagrams.comparisonSquare], []),
    (``Diagrams.core_factor, [``Diagrams.selected_fibration, ``Diagrams.path_iso,
      ``Diagrams.selectedIso_ι, ``Diagrams.selected_range, ``Diagrams.unstraighten_equiv,
      ``HigherToposTheory.SimplicialMappingPath.sourceComparison_rlp,
      ``HigherToposTheory.trivialKanFibrations_mappingPath_target_of_weakEquivalence], []),
    (``Diagrams.classifier_fibers, [``Diagrams.fiber_nonempty_iff, ``Diagrams.fiber_contractible,
      ``Diagrams.family_criterion, ``Diagrams.pullback_trivial], []),
    (``Diagrams.ambient_fiber, [``Diagrams.pointed_fiber, ``Diagrams.diagramPoint_eq,
      ``Diagrams.fiber_contractible, ``Diagrams.unrestricted_iff], []),
    (``edges, [``opposite, ``HigherToposTheory.coherentNerveEdgeEquiv], []),
    (``Presents.realize, [``MapOver.marked_iff, ``preserves_iff,
      ``HigherToposTheory.cartesianFibrationEquivalence_tfae], [``RSTT.Grothendieck.Straightening.compare]),
    (``recover_choices, [``Choices.pull_twice, ``Choices.pull, ``row_pullback], []),
    (``universal_relative, [``category_family, ``universal_square, ``nerve_pullback,
      ``LeanFormalizations.CompleteSegalSpaces.isReedyFibration_of_isPullback], []),
    (``universal_recover, [``recover_natural, ``reindex_comp, ``Choices.pull_comp,
      ``universal_square], []),
    (``compare_reindexed, [``between_equivalence, ``compare_restriction, ``covariant_square], []),
    (``universal_transport, [``edge_code, ``classification,
      ``HigherToposTheory.ClassifiesLargeCocartesianFibration.areEquivalentFunctors_edgePushforward],
      [``RSTT.Grothendieck.Straightening.straighten]),
    (``pullback_transport, [``transport,
      ``RSTT.Grothendieck.Straightening.Comparison.baseChange], []),
    (``output_present, [``present_covariant, ``covariant_classifies, ``present,
      ``RSTT.Grothendieck.Straightening.result_classifies], []),
    (``output_pullback, [``output_classifies, ``small_between,
      ``HigherToposTheory.ClassifiesCocartesianFibration.of_isPullback,
      ``RSTT.Grothendieck.Straightening.result_classifies], [])]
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
