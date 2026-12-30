import ModalUniverses
import ModalUniverses.WellFormed
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.Simplicial.DirectedUniverse.Modal.Resolved

#print axioms RSTT.ModalSTT.Derives.regular
#print axioms RSTT.ModalSTT.Universe.regularConstant
#print axioms dependent_objectwise
#print axioms flatPi_pull
#print axioms World.freeze_comp
#print axioms World.fresh_pair
#print axioms World.recBox_reindex
#print axioms World.recLocked_reindex
#print axioms World.counit_reindex
#print axioms World.sound
#print axioms World.TwoBinders.agrees
#print axioms World.TwoBinders.natural
#print axioms World.TwoBinders.eval_eliminate
#print axioms World.TwoBinders.realize
#print axioms RSTT.ModalSTT.TwoBinders.combine_typed
#print axioms RSTT.ModalSTT.TwoBinders.Comparison.typed
#print axioms RSTT.ModalSTT.TwoBinders.Comparison.beta
#print axioms RSTT.ModalSTT.TwoBinders.scoped_regular
#print axioms RSTT.ModalSTT.Derives.decode_pull
#print axioms RSTT.ModalSTT.Universe.lemma72
#print axioms World.CodesModel.models
#print axioms World.CodesModel.classifiesU
#print axioms World.CodesModel.classifiesS
#print axioms World.CodesModel.factor
#print axioms World.CodesModel.atS
#print axioms World.CodesModel.directed_univalence
#print axioms World.CodesModel.compare_paths
#print axioms World.CodesModel.natural
#print axioms World.CodesModel.generic_square
#print axioms World.CodesModel.lemma72
#print axioms World.CodesModel.equality
#print axioms RSTT.ModalSTT.Universe.regularGeneric
#print axioms RSTT.ModalSTT.Universe.specializeTheory
#print axioms World.CodesModel.typed_square
#print axioms World.CodesModel.specializes
#print axioms World.CodesModel.Varying.family
#print axioms World.CodesModel.Varying.lemma72
#print axioms World.CodesModel.Varying.contractible
#print axioms World.AtPoint.evaluates
#print axioms World.AtPoint.discrete
#print axioms World.AtPoint.atPoint
#print axioms World.AtPoint.reindex
#print axioms World.AtPoint.independent
#print axioms World.Relative.left
#print axioms World.LineTest.source_of_vertical
#print axioms World.LineTest.detects_after
#print axioms World.Detection.lines_iff
#print axioms World.Detection.reindex
#print axioms World.Detection.detects
#print axioms World.Detection.forward
#print axioms World.Detection.backward
#print axioms World.unit_surjective
#print axioms World.eval_extract
#print axioms World.actual_core
#print axioms World.Detection.field_equivalence
#print axioms World.Detection.toLines_equiv
#print axioms World.Detection.fromLines_equiv
#print axioms World.CodesModel.descend_space
#print axioms World.CodesModel.extract_iff_space
#print axioms World.CodesModel.null_iff_space
#print axioms World.CodesModel.directed_at
#print axioms World.absolute
#print axioms World.groupoid
#print axioms World.transfer_discrete
#print axioms RSTT.ModalSTT.Derives.instantiate

#print axioms World.CodesModel.Reading.principles
#print axioms World.CodesModel.Reading.output
#print axioms World.CodesModel.Reading.boundary
#print axioms World.CodesModel.Reading.counit
#print axioms RSTT.ModalSTT.Directed.Line.constant

#print axioms RSTT.ModalSTT.Directed.naturality
#print axioms RSTT.ModalSTT.Directed.Proves.type
#print axioms World.CodesModel.Reading.transfer
#print axioms World.CodesModel.Reading.naturality

#print axioms RSTT.ModalSTT.Directed.equality
#print axioms RSTT.ModalSTT.Directed.Data.regularSignature
#print axioms World.CodesModel.Internal.equality
#print axioms World.CodesModel.Internal.pointwise
#print axioms World.CodesModel.Internal.natural

#print axioms World.CodesModel.Structured.application
#print axioms World.CodesModel.Structured.diagonal

#print axioms World.CodesModel.Reading.function_eq
#print axioms World.CodesModel.Reading.function_at
#print axioms World.CodesModel.Reading.carry_pull
#print axioms World.CodesModel.Reading.compute_lift
#print axioms World.CodesModel.Reading.beta

#print axioms RSTT.ModalSTT.Directed.Diagram.natural
#print axioms World.CodesModel.Diagrams.internal
#print axioms World.CodesModel.Diagrams.naturality
#print axioms World.CodesModel.Diagrams.push_pull
#print axioms World.CodesModel.Diagrams.Presentation.endpoints
#print axioms World.CodesModel.Diagrams.Presentation.present_pull
#print axioms World.CodesModel.Diagrams.Presentation.dependent
#print axioms World.CodesModel.Diagrams.Presentation.dependent_pull
#print axioms World.CodesModel.Diagrams.Internal.transfer
#print axioms World.CodesModel.Diagrams.Internal.at_codes
#print axioms World.CodesModel.Diagrams.compute_transport
#print axioms World.CodesModel.Diagrams.hom_equivalence

#print axioms World.CodesModel.Diagrams.Yoneda.equivalence
#print axioms World.CodesModel.Diagrams.Yoneda.native
#print axioms World.CodesModel.Diagrams.Yoneda.Reading.agrees
#print axioms World.CodesModel.Diagrams.Yoneda.Reading.changes
#print axioms World.CodesModel.Diagrams.Yoneda.sectionAt_pull

#print axioms World.Categories.rezk
#print axioms World.Categories.rezk_decode
#print axioms World.Categories.named
#print axioms World.Categories.flatToCore_weak
#print axioms World.Categories.directed_weak
#print axioms World.Categories.inclusion
#print axioms World.Categories.Exponent.complete

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.DirectedUniverse.Modal.Resolved).isPrefixOf (privateToUserName n)
    || (`RSTT.ModalSTT).isPrefixOf (privateToUserName n)
    then acc.push n else acc) (#[] : Array Name)
  for n in [``dependent_objectwise,
      ``World.Categories.rezk,
      ``World.Categories.rezk_decode,
      ``World.Categories.named,
      ``World.Categories.flatToCore_weak,
      ``World.Categories.directed_weak,
      ``World.Categories.inclusion,
      ``World.Categories.Exponent.complete,
      ``World.CodesModel.Diagrams.Yoneda.equivalence,
      ``World.CodesModel.Diagrams.Yoneda.native,
      ``World.CodesModel.Diagrams.Yoneda.Reading.agrees,
      ``World.CodesModel.Diagrams.Yoneda.Reading.changes,
      ``World.CodesModel.Diagrams.Yoneda.sectionAt_pull,
      ``RSTT.ModalSTT.Directed.Diagram.natural,
      ``World.CodesModel.Diagrams.internal,
      ``World.CodesModel.Diagrams.naturality,
      ``World.CodesModel.Diagrams.push_pull,
      ``World.CodesModel.Diagrams.Presentation.endpoints,
      ``World.CodesModel.Diagrams.Presentation.present_pull,
      ``World.CodesModel.Diagrams.Presentation.dependent,
      ``World.CodesModel.Diagrams.Presentation.dependent_pull,
      ``World.CodesModel.Diagrams.Internal.transfer,
      ``World.CodesModel.Diagrams.Internal.at_codes,
      ``World.CodesModel.Diagrams.compute_transport,
      ``World.CodesModel.Diagrams.hom_equivalence,
      ``World.CodesModel.Reading.function_eq,
      ``World.CodesModel.Reading.function_at,
      ``World.CodesModel.Reading.carry_pull,
      ``World.CodesModel.Reading.compute_lift,
      ``World.CodesModel.Reading.beta,
      ``World.CodesModel.Structured.application,
      ``World.CodesModel.Structured.diagonal,
      ``RSTT.ModalSTT.Directed.equality,
      ``RSTT.ModalSTT.Directed.Data.regularSignature,
      ``World.CodesModel.Internal.equality,
      ``World.CodesModel.Internal.pointwise,
      ``World.CodesModel.Internal.natural,
      ``RSTT.ModalSTT.Directed.naturality,
      ``RSTT.ModalSTT.Directed.Proves.type,
      ``World.CodesModel.Reading.transfer,
      ``World.CodesModel.Reading.naturality,
      ``World.CodesModel.Reading.principles,
      ``World.CodesModel.Reading.output,
      ``World.CodesModel.Reading.boundary,
      ``World.CodesModel.Reading.counit,
      ``RSTT.ModalSTT.Directed.Line.constant,
      ``flatPi_pull,
      ``World.freeze_comp,
      ``World.fresh_pair,
      ``World.sound,
      ``RSTT.ModalSTT.Derives.decode_pull,
      ``RSTT.ModalSTT.Universe.lemma72,
      ``World.CodesModel.models,
      ``World.CodesModel.classifiesU,
      ``World.CodesModel.classifiesS,
      ``World.CodesModel.factor,
      ``World.CodesModel.atS,
      ``World.CodesModel.directed_univalence,
      ``World.CodesModel.compare_paths,
      ``World.CodesModel.natural,
      ``World.CodesModel.generic_square,
      ``World.CodesModel.lemma72,
      ``World.CodesModel.equality,
      ``World.AtPoint.evaluates,
      ``World.AtPoint.discrete,
      ``World.AtPoint.atPoint,
      ``World.AtPoint.reindex,
      ``World.AtPoint.independent,
      ``World.Relative.left,
      ``World.LineTest.source_of_vertical,
      ``World.LineTest.detects_after,
      ``World.Detection.lines_iff,
      ``World.Detection.reindex,
      ``World.Detection.detects,
      ``World.Detection.forward,
      ``World.Detection.backward,
      ``World.CodesModel.Varying.contractible,
      ``World.TwoBinders.realize,
      ``World.unit_surjective,
      ``World.eval_extract,
      ``World.actual_core,
      ``World.Detection.field_equivalence,
      ``World.Detection.toLines_equiv,
      ``World.Detection.fromLines_equiv,
      ``World.CodesModel.descend_space,
      ``World.CodesModel.extract_iff_space,
      ``World.CodesModel.null_iff_space,
      ``World.CodesModel.directed_at,
      ``World.absolute,
      ``World.groupoid,
      ``World.transfer_discrete,
      ``RSTT.ModalSTT.Derives.instantiate] do
    unless names.contains n do throwError "Missing {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in ModalUniverses."

  -- Follow dependencies only inside the two namespaces audited above.
  -- The raw program, the uniform semantic proof and the universe action
  -- have distinct mathematical inputs.
  let tests := [
    (``World.Categories.directed_weak, [``World.Categories.enriched_weak,
      ``World.Categories.hom_weak, ``World.actual_core,
      ``HigherToposTheory.catInfinity.homIsoULiftEquivalenceCore]),
    (``World.Categories.rezk, [``RSTT.Simplicial.Split.Classified.rezk_iff,
      ``World.Categories.complete]),
    (``World.CodesModel.Diagrams.Yoneda.native, [``World.CodesModel.Diagrams.Yoneda.slice,
      ``World.CodesModel.Diagrams.Yoneda.eval_weak,
      ``World.CodesModel.Diagrams.Yoneda.recover,
      ``World.CodesModel.Diagrams.Yoneda.restore,
      ``World.CodesModel.Diagrams.unique,
      ``Pointed.compare,
      ``World.CodesModel.Diagrams.Yoneda.origin,
      ``World.CodesModel.Diagrams.Yoneda.finish,
      ``World.CodesModel.Diagrams.Yoneda.stationary]),
    (``World.CodesModel.Diagrams.Yoneda.Reading.agrees, [``World.CodesModel.Diagrams.Yoneda.Reading.identity,
      ``RSTT.Simplicial.Split.External.Lines.evalAt]),
    (``World.CodesModel.Diagrams.internal, [``RSTT.ModalSTT.Directed.Diagram.natural,
      ``World.CodesModel.Diagrams.transfer,
      ``World.CodesModel.Diagrams.follows,
      ``World.CodesModel.Diagrams.mapped,
      ``World.CodesModel.Diagrams.unique,
      ``Pointed.compare,
      ``World.CodesModel.Reading.field,
      ``World.sound]),
    (``World.CodesModel.Diagrams.Internal.at_codes, [``World.CodesModel.Diagrams.Internal.transfer,
      ``World.CodesModel.Diagrams.Internal.trans,
      ``World.CodesModel.Diagrams.Sections.abstractPath,
      ``RSTT.Simplicial.DirectedUniverse.Modal.DU.path]),
    (``World.CodesModel.Diagrams.compute_transport, [``World.CodesModel.Diagrams.Presentation.fields,
      ``World.CodesModel.Diagrams.Sections.compute,
      ``RSTT.Simplicial.DirectedUniverse.Action.evaluate]),
    (``World.CodesModel.Reading.beta, [``World.CodesModel.Reading.compute,
      ``World.CodesModel.Reading.output_value, ``Pointed.compare, ``Pointed.realizing,
      ``RSTT.Simplicial.DirectedUniverse.Action.chosen]),
    (``World.CodesModel.Reading.function_at, [``World.CodesModel.Reading.evaluate,
      ``RSTT.Simplicial.DirectedUniverse.Action.evaluate]),
    (``World.CodesModel.Structured.application, [``World.CodesModel.Structured.preserves,
      ``World.CodesModel.Structured.send_field, ``World.CodesModel.Reading.transfer,
      ``World.CodesModel.Reading.output, ``World.CodesModel.Structured.apply_along,
      ``Pointed.realizing, ``Pointed.compare, ``World.CodesModel.deformation_of_path,
      ``World.CodesModel.path_of_deformation, ``World.TwoBinders.eliminate]),
    (``World.CodesModel.Structured.diagonal, [``World.CodesModel.Structured.natural]),
    (``World.CodesModel.Internal.equality, [``RSTT.ModalSTT.Directed.equality,
      ``RSTT.ModalSTT.Directed.fixes, ``RSTT.ModalSTT.Directed.naturality,
      ``World.CodesModel.Reading.transfer, ``Pointed.realizing, ``Pointed.compare,
      ``World.CodesModel.path_lam, ``World.sound]),
    (``World.CodesModel.Internal.natural, [``RSTT.ModalSTT.Directed.Data.proof,
      ``RSTT.ModalSTT.Directed.naturality, ``World.CodesModel.Reading.transfer,
      ``World.CodesModel.Reading.output, ``World.CodesModel.deformation_of_path]),
    (``World.CodesModel.Reading.naturality, [``RSTT.ModalSTT.Directed.naturality,
      ``World.CodesModel.Reading.transfer, ``World.sound, ``World.CodesModel.Reading.action,
      ``World.CodesModel.Reading.output, ``Pointed.realizing, ``Pointed.compare,
      ``World.CodesModel.path_of_deformation]),
    (``World.CodesModel.Reading.principles, [``World.CodesModel.directed_at,
      ``World.Detection.forward, ``World.Detection.backward]),
    (``World.CodesModel.equality, [``RSTT.ModalSTT.Universe.lemma72, ``World.sound,
      ``World.CodesModel.specialized, ``World.CodesModel.natural, ``Pointed.realizing,
      ``World.CodesModel.compare_paths, ``World.CodesModel.path_lam]),
    (``World.CodesModel.Varying.contractible, [``World.CodesModel.Varying.family,
      ``Pointed.fixes, ``Pointed.realizing, ``World.CodesModel.path_lam]),
    (``World.CodesModel.directed_at, [``World.CodesModel.directed_iff,
      ``RSTT.Simplicial.DirectedUniverse.Inverse.directed_univalence]),
    (``World.Detection.toLines_equiv, [``World.Detection.field_equivalence,
      ``World.Detection.toLines, ``World.Detection.fromLines, ``World.Detection.detects,
      ``World.Relative.left, ``World.LineTest.source_of_vertical]),
    (``World.Detection.fromLines_equiv, [``World.Detection.field_equivalence,
      ``World.Detection.toLines, ``World.Detection.fromLines]),
    (``World.CodesModel.null_iff_space, [``World.Detection.detects, ``World.AtPoint.reindex,
      ``World.CodesModel.factor, ``World.CodesModel.descend_space, ``World.unit_surjective])]
  let internal := names.foldl (fun s n => s.insert n) ({} : NameSet)
  for (n, required) in tests do
    let mut seen : NameSet := {}
    let mut todo := [n]
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      unless internal.contains k do continue
      let some ci := env.find? k | continue
      todo := ci.type.getUsedConstants.toList ++ todo
      if let some v := ci.value? (allowOpaque := true) then
        todo := v.getUsedConstants.toList ++ todo
    if n == ``World.CodesModel.Internal.equality || n == ``World.CodesModel.Internal.natural then
      for old in [``RSTT.ModalSTT.Universe.WithNatural, ``RSTT.ModalSTT.Universe.proof,
          ``World.CodesModel.specialized, ``World.CodesModel.witness,
          ``World.CodesModel.natural, ``Pointed.natural, ``Pointed.fixes,
          ``World.CodesModel.equality, ``World.CodesModel.Varying.contractible] do
        if seen.contains old then throwError "Unexpected dependency {old} in {n}"
    for d in required do
      unless seen.contains d do throwError "Missing {d} in {n}"
  logInfo m!"Verified {tests.length} proof dependency tests in ModalUniverses."
