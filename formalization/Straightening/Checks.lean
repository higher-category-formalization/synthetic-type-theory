import Straightening
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.Grothendieck.Straightening

#print axioms roundTrip
#print axioms exists_comparison
#print axioms baseChangeFiber
#print axioms action
#print axioms exists_comparison_iff
#print axioms grothendieck_iff
#print axioms Comparison.restrict_categorical
#print axioms Comparison.mapping_family
#print axioms Comparison.mapping_weak
#print axioms Enriched.nerve_equivalence
#print axioms Strictification.classify_equivalence
#print axioms Strictification.classifier_equivalence
#print axioms unstraighten_equivalence
#print axioms straighten_equivalence
#print axioms straightening_equivalence
#print axioms unstraighten_comparison
#print axioms straighten_comparison
#print axioms Lifted.Evaluates.universalIso
#print axioms Lifted.reverse_unit
#print axioms Strictification.classifier_vertex
#print axioms Strictification.index_evaluates
#print axioms Strictification.geometric
#print axioms result_classifies
#print axioms straightened_classifies
#print axioms reindex_unstraighten
#print axioms reindex_straighten
#print axioms reindex_comp
#print axioms reindex_marked
#print axioms SharpPullback.comp_families
#print axioms markedPullback_classifies
#print axioms pullback_comparison
#print axioms enriched_homotopy
#print axioms Strictification.enriched_replacement
#print axioms Strictification.classifier_naturality
#print axioms rectify_naturality
#print axioms restricted_comparison
#print axioms realize_restriction
#print axioms diagramPullback_proj
#print axioms diagramPullback_fibrant
#print axioms pullbackIso_inv_family
#print axioms enrichedPullbackIso
#print axioms underlyingPullbackIso
#print axioms baseAction_comp
#print axioms baseAction_marked
#print axioms marked_unstraighten
#print axioms marked_straighten
#print axioms marked_reindex
#print axioms markedPullback_id
#print axioms markedPullback_comp
#print axioms markedPullback_homotopic
#print axioms markedPullback_equivalence
#print axioms parameter_naturality
#print axioms Comparison.resolved_mapping_weak
#print axioms Canonical.resolution_section
#print axioms Canonical.resolution_retraction
#print axioms Canonical.inputMapping_family
#print axioms Canonical.inputMapping_weak
#print axioms Parameter.factor
#print axioms Parameter.strength_natural
#print axioms Parameter.fiber_factor
#print axioms Parameter.prepare_natural
#print axioms Canonical.intoValue_natural
#print axioms Canonical.inputMapping_fiber
#print axioms Canonical.inputMapping_fiber_ext

open Lean in
run_meta do
  let env ← getEnv
  let modules := [`Straightening.Small, `Straightening.Geometry, `Straightening.Large,
    `Straightening.Mapping, `Straightening.Enriched, `Straightening.Bridge, `Straightening.Canonical,
    `Straightening.Strength, `Straightening.Fiber, `Straightening.Evaluation,
    `Straightening.Strictification, `Straightening.Projective, `Straightening.Equivalence,
    `Straightening.Vertex, `Straightening.Lifted, `Straightening.LiftedEvaluation,
    `Straightening.LiftedReversal, `Straightening.LiftedUniversal, `Straightening.Factor,
    `Straightening.Geometric, `Straightening.Result, `Straightening.Reflect,
    `Straightening.BaseChange, `Straightening.SharpPullback, `Straightening.MarkedPullback,
    `Straightening.DiagramRestriction, `Straightening.DiagramPullback,
    `Straightening.PresentationMap, `Straightening.ProjectiveReplacement,
    `Straightening.EnrichedHomotopy, `Straightening.RealizeRestriction,
    `Straightening.ClassifierPair, `Straightening.ClassifierSquare,
    `Straightening.ClassifierAction, `Straightening.ClassifierNaturality,
    `Straightening.CovariantNaturality, `Straightening.LiftedPaths,
    `Straightening.BaseAction, `Straightening.AmbientPullback,
    `Straightening.TransposedAction, `Straightening.PullbackComponent,
    `Straightening.PullbackFamily, `Straightening.PullbackNaturality,
    `Straightening.NaturalSquares, `Straightening.WhiskerSquare,
    `Straightening.EnrichedPullbackIso, `Straightening.MarkedRestriction,
    `Straightening.Naturality]
  for mod in modules do
    unless env.header.moduleNames.contains mod do throwError "Missing import {mod}"
  let localDecl := fun n => match env.getModuleIdxFor? n with
    | none => false
    | some i => (`Straightening).isPrefixOf env.header.moduleNames[i.toNat]!
  let names := env.constants.fold (fun acc n _ =>
    if localDecl n then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in Straightening."

  -- Stop at the public interface of dependencies. Check separately how
  -- the comparison acts and why it is invertible.
  let tests := [
    (``exists_comparison, [``RSTT.Grothendieck.Straightening.small_iff, ``comparison_iff], []),
    (``exists_comparison_iff, [``large_iff, ``code_surjective, ``fibers_op], []),
    (``Comparison.mapping_family, [``Comparison.mapping], [``postcomp, ``Comparison.mapping_weak]),
    (``Comparison.mapping_weak, [``Comparison.backward, ``Comparison.forward, ``postcomp], []),
    (``Enriched.nerve_equivalence, [``Enriched.models_exist,
      ``HigherToposTheory.markedStraightening_quillenEquivalence_iff_bifibrantNerveEquivalence], []),
    (``Strictification.classifier_equivalence, [``Strictification.projectiveIso,
      ``Strictification.bifibrant_iff, ``Strictification.objects_bijective, ``Strictification.valueIso,
      ``HigherToposTheory.CatInfinityMarkedModel.nerveIso,
      ``HigherToposTheory.StrictSimplicialDiagrams.projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient],
      [``Enriched.nerve_equivalence, ``exists_comparison]),
    (``unstraighten_equivalence, [``Strictification.classifier_equivalence, ``Enriched.nerve_equivalence,
      ``HigherToposTheory.catInfinityOpposite_equivalence], [``exists_comparison]),
    (``straightening_equivalence, [``unstraighten_equivalence, ``Inverse.choose,
      ``SSet.categoricalEquivalences_iff_exists_inverse], [``exists_comparison, ``Comparison.unique]),
    (``result_classifies, [``Strictification.geometric, ``result_marked, ``rectified_homotopic,
      ``HigherToposTheory.bifibrantRightNerveMap_vertex], [``exists_comparison, ``Comparison.unique]),
    (``Strictification.geometric, [``Strictification.classifier_vertex, ``Lifted.reverse_unit,
      ``Strictification.index_evaluates, ``Lifted.Evaluates.universalIso,
      ``RSTT.Grothendieck.Diagram.recover], [``unstraighten_equivalence]),
    (``Lifted.Evaluates.universalIso, [``Lifted.unstraighteningIso, ``Lifted.Evaluates.iso,
      ``Lifted.Evaluates.component, ``HigherToposTheory.coherentMarkedUnstraighteningPullbackIso], []),
    (``straightened_classifies, [``result_classifies, ``weak_of_vertex_iso, ``straightening_equivalence,
      ``HigherToposTheory.nerveHomotopyCategoryToComponents], [``exists_comparison]),
    (``reindex_comp, [``reindex_straighten, ``straightening_equivalence, ``restrict],
      [``result_classifies, ``straightened_classifies]),
    (``markedPullback, [``SharpPullback.allObjects, ``SharpPullback.map_id,
      ``SharpPullback.comp_families, ``HigherToposTheory.MarkedSSet.sharpMapOverRestriction_fst],
      [``reindex, ``unstraightenFunctor]),
    (``pullback_comparison, [``markedPullback_vertex, ``reindex_marked, ``straightened_classifies,
      ``HigherToposTheory.MarkedSSet.exists_strongInverse_of_isCartesianEquivalence], []),
    (``replacement, [``Strictification.enriched_replacement, ``diagramPullback_fibrant,
      ``HigherToposTheory.SimplicialArrowFactorization.projectiveChunkFactorizations,
      ``HigherToposTheory.StrictSimplicialDiagrams.SimplicialChunk.exists_bifibrantFamily],
      [``result_classifies, ``exists_comparison]),
    (``Strictification.classifier_naturality, [``Strictification.Parametric.lhs_eq,
      ``Strictification.Parametric.rhs_eq, ``Strictification.Parametric.inputs_induce,
      ``Strictification.Parametric.left_square, ``Strictification.Parametric.right_square,
      ``Strictification.Parametric.point_natural, ``diagramPullback_proj,
      ``DiagramRestriction.restricted_map, ``enriched_homotopy,
      ``HigherToposTheory.areHomotopic_nerve_of_enrichedTransformation],
      [``Strictification.classifier_vertex, ``result_classifies]),
    (``realize_restriction, [``replacement, ``rectify_naturality, ``correction_naturality,
      ``Strictification.classifier_naturality, ``right_comparison,
      ``enriched_map_natural, ``lifted_homotopy], [``pullback_comparison, ``result_classifies]),
    (``enrichedPullbackIso, [``pullbackIso_hom_natural, ``pullbackIso_inv_family, ``BaseChange.project,
      ``diagramPullback_proj, ``SharpPullback.family,
      ``HigherToposTheory.coherentMarkedUnstraighteningPullbackIso,
      ``HigherToposTheory.coherentMarkedUnstraighteningPullbackIso_homEquiv],
      [``straightening_equivalence, ``exists_comparison]),
    (``marked_reindex, [``realized_pullback, ``realize_restriction, ``pullbackIso_hom_natural,
      ``bifibrant_homotopy, ``Strictification.classifier_naturality, ``marked_unstraighten],
      [``pullback_comparison, ``reindex_marked, ``result_classifies]),
    (``baseAction_comp, [``tensor_post, ``baseAction_straighten,
      ``straightening_equivalence, ``CategoryTheory.MonoidalClosed.assoc_assoc],
      [``reindex_comp, ``markedPullback_comp]),
    (``markedPullback_homotopic, [``baseAction_at, ``specialize_lifted, ``marked_reindex],
      [``markedPullback_vertex]),
    (``parameter_naturality, [``marked_unstraighten, ``Strictification.Parametric.via_uncurry],
      [``result_classifies]),
    (``Canonical.resolution_retraction, [``Canonical.resolution_section, ``strong_retraction], []),
    (``Canonical.inputMapping_family, [``Canonical.inputMapping, ``Enriched.Resolution.mapping],
      [``Canonical.inputMapping_weak, ``Enriched.exists_resolution]),
    (``Canonical.inputMapping_fiber, [``Canonical.inputMapping_family, ``Parameter.fiber_factor,
      ``Parameter.factor, ``Parameter.component_eval,
      ``HigherToposTheory.coherentMarkedUnstraighteningFiberIso,
      ``HigherToposTheory.MarkedSimplicialPresheafDiagram.diagramSharpMapHomEquiv_component],
      [``Canonical.inputMapping_weak, ``Enriched.exists_resolution]),
    (``Canonical.intoValue_natural, [``Parameter.prepare_natural, ``Parameter.strength_natural],
      [``Canonical.inputMapping_fiber, ``Canonical.inputMapping_weak]),
    (``Canonical.inputMapping_weak, [``Canonical.exists_section, ``Canonical.evaluationIso,
      ``Canonical.project_weak, ``Enriched.mapping_weak, ``Comparison.forward, ``Comparison.backward],
      [``Enriched.exists_resolution])]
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
