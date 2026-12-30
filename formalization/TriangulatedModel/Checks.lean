import TriangulatedModel
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open TinyInterval.Derived RSTT.Triangulated
#print axioms Interval.flatEndpoints
#print axioms Interval.fibrant
#print axioms Interval.diagonal
#print axioms RSTT.Triangulated.compare
#print axioms discrete_iff
#print axioms separate_maps
#print axioms simplex_maps
#print axioms dependentTranspose_forget
#print axioms sections_kan
#print axioms Identity.fibration
#print axioms Identity.induction
#print axioms Identity.idToModal_refl
#print axioms sharp_normal
#print axioms Universe.recognized
#print axioms Universe.Split.natural
#print axioms Universe.relative
#print axioms Universe.fibrant
#print axioms Universe.total_fibrant
#print axioms Products.fibration
#print axioms Contracts.criterion
#print axioms Fibers.detects
#print axioms Fibers.unique
#print axioms Fibers.relative
#print axioms Universe.Maps.extend
#print axioms Universe.Equivalences.target_trivial
#print axioms Universe.Equivalences.refl_map
#print axioms Universe.Equivalences.witnesses
#print axioms Universe.univalence
#print axioms Universe.Cumulative.decodeIso_natural
#print axioms Universe.Cumulative.universe_pullback
#print axioms Universe.HasCode.pi
#print axioms Universe.HasCode.stable_diagonal
#print axioms Modal.sharpStable
#print axioms Modal.flat_after
#print axioms Modal.substitute
#print axioms Modal.named_anodyne
#print axioms Universe.small_replacement
#print axioms Modal.flat_code
#print axioms Modal.flat_sharp
#print axioms Modal.code_subst
#print axioms Simplicial.glue
#print axioms Simplicial.embedded
#print axioms Universe.Equivalences.reindexed
#print axioms Simplicial.reflection_relative
#print axioms Simplicial.criterion
#print axioms Simplicial.idempotent
#print axioms Flat.internal_criterion
#print axioms Flat.internal_out
#print axioms Flat.discrete_internal
#print axioms Flat.internal6
#print axioms Flat.axiom7
#print axioms Simplicial.Test.reflection_iff
#print axioms Simplicial.Test.contractible
#print axioms Simplicial.Test.coded
#print axioms Chain.restrict_fib
#print axioms Reflect.fib
#print axioms Reflect.classified
#print axioms Reflect.criterion
#print axioms Reflect.internal
#print axioms Reflect.universal
#print axioms Reflect.axiom7
#print axioms Reflect.relative7
#print axioms Reflect.Codes.recognize
#print axioms Reflect.Codes.decode_reflect
#print axioms Reflect.Codes.simplicial
#print axioms Reflect.Codes.internal
#print axioms Reflect.Codes.hat_universal

#print axioms Transpose.at_level
#print axioms Transpose.dependent
#print axioms Transpose.axiom8
#print axioms Transpose.computes
#print axioms Modal.Paths.internal
#print axioms Context.Locked.axiom3
#print axioms Context.Locked.apply_refl
#print axioms Context.Locked.applyPath_pull
#print axioms Context.Locked.onPaths_weak
#print axioms Context.Locked.onPaths_graph
#print axioms Context.Locked.smallAxiom3_subst
#print axioms Context.Locked.smallIsEquiv_bounded

#print axioms Crisp.point_action
#print axioms Crisp.axiom8
#print axioms Crisp.apply_intro
#print axioms Crisp.axiom8_adjunction
#print axioms Crisp.Generic.represents
#print axioms Crisp.Generic.pulled_counit
#print axioms Crisp.Generic.proof_pull
#print axioms Crisp.Generic.equivalence
#print axioms Crisp.proof_code
#print axioms Crisp.counit
#print axioms Crisp.Generic.choose_subst

#print axioms Crisp.Tests.rule5
#print axioms Crisp.Tests.rule6
#print axioms Crisp.Tests.rule7
#print axioms Crisp.Tests.all_fib
#print axioms Crisp.Tests.cube_code
#print axioms Crisp.Tests.simplex_code
#print axioms Crisp.Tests.premise_code
#print axioms Crisp.Tests.implication6
#print axioms Crisp.Tests.relative7
#print axioms Crisp.Tests.conclusion_code

#print axioms Crisp.Spec.counits
#print axioms Crisp.Spec.computes
#print axioms Crisp.Spec.satisfies_good
#print axioms Crisp.Spec.invertible
#print axioms Crisp.Spec.Selection.good
#print axioms Crisp.Spec.Package.proof_fib
#print axioms Crisp.Spec.Package.closed
#print axioms Crisp.Spec.Package.tuple_counit
#print axioms Crisp.Spec.Package.applied_pull
#print axioms Crisp.Spec.Package.stable
#print axioms Crisp.Spec.Package.tuple_code
#print axioms Crisp.Spec.Package.section_over

#print axioms Simplicial.Relative.criterion
#print axioms Simplicial.Relative.eliminate
#print axioms Simplicial.Family.internal
#print axioms Simplicial.Family.contractible
#print axioms Simplicial.Family.coded

#print axioms Reflect.enriched
#print axioms Reflect.internal_localization
#print axioms Reflect.induction
#print axioms Reflect.induction_absolute
#print axioms Reflect.Model.structureOn
#print axioms Reflect.Model.left
#print axioms Reflect.Model.right_proper

#print axioms Simplicial.Family.substituted
#print axioms Simplicial.Family.proof_contractible
#print axioms Context.Family.isSimp_iff
#print axioms Context.Family.insertion_iff
#print axioms Context.Reflection.elim
#print axioms Context.Reflection.beta
#print axioms Context.Reflection.elim_pull
#print axioms Context.Reflection.beta_pull

#print axioms Simplicial.Codes.simplicial
#print axioms Simplicial.Codes.recognize
#print axioms Context.SimplicialUniverse.simplicial
#print axioms Context.SimplicialUniverse.terms
#print axioms Context.SimplicialUniverse.classified
#print axioms Context.SimplicialUniverse.decoded_reflection
#print axioms Reflect.Model.pi
#print axioms Reflect.Model.identity

#print axioms HomotopyPushout.stable
#print axioms HomotopyPushout.bounded_sum
#print axioms HomotopyPushout.gluePath_base
#print axioms HomotopyPushout.gluePath_value

#print axioms HomotopyPushout.geometric
#print axioms HomotopyPushout.geometric_witness
#print axioms HomotopyPushout.presentation
#print axioms HomotopyPushout.restrict_track
#print axioms HomotopyPushout.eliminate

#print axioms HomotopyPushout.Transport.carry
#print axioms HomotopyPushout.Transport.action
#print axioms HomotopyPushout.Transport.action_reindexed
#print axioms HomotopyPushout.Transport.equality_square
#print axioms HomotopyPushout.Transport.apd_beta

#print axioms HomotopyPushout.Branches.equivalence
#print axioms HomotopyPushout.Branches.witnesses
#print axioms HomotopyPushout.Branches.left_value
#print axioms HomotopyPushout.Branches.right_value
#print axioms HomotopyPushout.Branches.lift_value
#print axioms HomotopyPushout.Branches.action_value
#print axioms HomotopyPushout.Branches.transported

#print axioms HomotopyPushout.Substitution.path_project
#print axioms HomotopyPushout.Motive.classified
#print axioms HomotopyPushout.Rule.simultaneous_beta
#print axioms HomotopyPushout.Rule.gluing_compute
#print axioms HomotopyPushout.Spans.all_spans
#print axioms HomotopyPushout.Spans.pushout
#print axioms HomotopyPushout.Spans.at_span
#print axioms HomotopyPushout.Spans.witnesses

#print axioms HomotopyPushout.VariableGlue.cone_path
#print axioms HomotopyPushout.VariableGlue.at_chosen
#print axioms HomotopyPushout.VariableGlue.term
#print axioms HomotopyPushout.VariableGlue.first_beta
#print axioms HomotopyPushout.VariableGlue.second_beta
#print axioms HomotopyPushout.VariableGlue.selected_trivial
#print axioms HomotopyPushout.VariableGlue.SplitRule.apply_beta
#print axioms HomotopyPushout.VariableGlue.SplitRule.change
#print axioms HomotopyPushout.Primitive.beta
#print axioms HomotopyPushout.Primitive.fst_value
#print axioms HomotopyPushout.Primitive.snd_value
#print axioms HomotopyPushout.Primitive.operation_change

#print axioms Context.Arrows.terms
#print axioms Context.Arrows.name_natural
#print axioms Context.Arrows.cartesian
#print axioms HomotopyPushout.Primitive.Inputs.cartesian
#print axioms HomotopyPushout.Primitive.Inputs.beta
#print axioms HomotopyPushout.Primitive.Inputs.grouped
#print axioms HomotopyPushout.Primitive.Inputs.evaluate_change

#print axioms Identity.tag_square
#print axioms Products.comparison_square
#print axioms Context.Family.piTag_square
#print axioms Context.Family.piValue_beta
#print axioms HomotopyPushout.Primitive.Constructors.application_value
#print axioms HomotopyPushout.Primitive.Constructors.glue_square
#print axioms HomotopyPushout.Primitive.Constructors.trace

#print axioms HomotopyPushout.Primitive.Motives.square
#print axioms HomotopyPushout.Primitive.Motives.evaluate
#print axioms HomotopyPushout.Primitive.Motives.joint_iso
#print axioms HomotopyPushout.Primitive.Motives.selected_iso
#print axioms HomotopyPushout.Primitive.Motives.proves
#print axioms HomotopyPushout.Primitive.Motives.pushElim
#print axioms HomotopyPushout.Primitive.Motives.first
#print axioms HomotopyPushout.Primitive.Motives.second

#print axioms Context.Arrows.classify_change
#print axioms Context.OpenSpan.pushout_change
#print axioms Context.OpenSpan.left_change
#print axioms Context.OpenSpan.right_change
#print axioms Context.OpenSpan.primitive_change
#print axioms Context.OpenSpan.instance_change
#print axioms Context.OpenSpan.change_first
#print axioms Context.OpenSpan.change_second
#print axioms Context.RawPush.push_app
#print axioms Context.Russell.Elab.openPushout

#print axioms Context.Locked.Mapping.action_beta
#print axioms Context.Locked.Mapping.action_change
#print axioms Context.Locked.out_beta
#print axioms Context.Locked.out_change
#print axioms Context.Locked.flatPathMap_pull
#print axioms Context.Russell.Elab.outBeta
#print axioms Context.Russell.Elab.mapFlatBeta
#print axioms Context.Russell.Elab.flatAction
#print axioms Context.Russell.Elab.flatPathBeta

#print axioms Context.Russell.Elab.forget

#print axioms Context.Presents.evaluate
#print axioms Context.A8.realizes
#print axioms Context.A8.eps_change
#print axioms Context.FiberMap.image_eq
#print axioms Context.A8.action_change
#print axioms Context.A8.action_beta
#print axioms Context.A8.via_counit
#print axioms Context.A8.equivalent
#print axioms Context.A8.contractible
#print axioms Context.A8.split_beta

#print axioms Context.Russell.Elab.tinyAction
#print axioms Context.Russell.Elab.tinyProof
#print axioms Context.Russell.CrispPair.result

#print axioms Context.Family.ap_pull
#print axioms Context.FunctionPath.change
#print axioms Context.Russell.Elab.apRefl
#print axioms Context.Russell.Elab.expandPath
#print axioms Context.Russell.Elab.convertPath

#print axioms HomotopyPushout.Binary.sharp_raw
#print axioms HomotopyPushout.Binary.trivial
#print axioms HomotopyPushout.Binary.witness
#print axioms HomotopyPushout.Binary.inl_change
#print axioms HomotopyPushout.Binary.inr_change
#print axioms HomotopyPushout.Binary.stable_below
#print axioms HomotopyPushout.Binary.Rule.exists_witness
#print axioms HomotopyPushout.Binary.Rule.apply_beta
#print axioms HomotopyPushout.Binary.Rule.right_beta
#print axioms HomotopyPushout.Binary.Rule.change

#print axioms HomotopyPushout.Binary.Universal.sum_change
#print axioms HomotopyPushout.Binary.Universal.open_beta
#print axioms HomotopyPushout.Binary.Universal.apply_beta
#print axioms HomotopyPushout.Binary.Universal.apply_change
#print axioms HomotopyPushout.Binary.Universal.left_value
#print axioms HomotopyPushout.Binary.Universal.right_value
#print axioms HomotopyPushout.Binary.Universal.proof_change
#print axioms HomotopyPushout.Binary.Universal.compute_left
#print axioms HomotopyPushout.Binary.Universal.compute_right
#print axioms HomotopyPushout.Binary.Universal.left_eval
#print axioms HomotopyPushout.Binary.Universal.right_eval
#print axioms Context.Russell.Elab.sumEvidence
#print axioms Context.Russell.Elab.openSum
#print axioms Context.Russell.Elab.sumInputs
#print axioms Context.RawSum.sum_app

#print axioms Truncation.mono_factor
#print axioms Truncation.fibration_of_rows
#print axioms Truncation.inclusion_fib
#print axioms Truncation.inc_inclusion
#print axioms Truncation.epi_of_pullback
#print axioms Truncation.trivial_cover
#print axioms Truncation.proof_eq
#print axioms Truncation.trivial
#print axioms Truncation.contract_sections
#print axioms Truncation.weak_at
#print axioms Truncation.along_epi
#print axioms Truncation.Rule.small
#print axioms Truncation.Rule.unit_unique
#print axioms Truncation.Rule.exists_witness
#print axioms Truncation.Rule.apply_beta
#print axioms Truncation.Rule.motive_beta
#print axioms Truncation.Rule.term
#print axioms Truncation.Rule.map_beta
#print axioms Truncation.Rule.property_beta
#print axioms Truncation.Rule.proof_beta
#print axioms Truncation.Rule.change

#print axioms Truncation.Universal.trunc_change
#print axioms Truncation.Universal.apply_beta
#print axioms Truncation.Universal.map_beta
#print axioms Truncation.Universal.mere_beta
#print axioms Truncation.Universal.proof_change
#print axioms Truncation.Universal.compute
#print axioms Truncation.Universal.eval_unit
#print axioms Truncation.Universal.apply_unit
#print axioms Truncation.Universal.unit_change
#print axioms Context.Russell.Elab.truncApply
#print axioms Context.Russell.Elab.truncPair
#print axioms Context.Russell.Elab.truncMere
#print axioms Context.Russell.Elab.truncEvidence
#print axioms Context.Russell.Elab.truncInput
#print axioms Context.Russell.constants
#print axioms Context.RawTrunc.result_eq

#print axioms Truncation.indexed_square
#print axioms Truncation.from_mere
#print axioms Truncation.mere_trivial
#print axioms Truncation.detects
#print axioms Truncation.Universal.induced_eq
#print axioms Truncation.Universal.detects
#print axioms Truncation.Universal.idempotent
#print axioms Truncation.Universal.mere_after
#print axioms Context.Family.quote_square
#print axioms Context.Family.unquoteTerm_pull
#print axioms Context.Russell.Elab.code_iff
#print axioms Context.Russell.Elab.value_iff
#print axioms Context.Russell.Elab.intoTrunc
#print axioms Context.Russell.Elab.intoSum
#print axioms Context.Russell.unit_or_empty

#print axioms Context.Locked.Transport.raw
#print axioms Context.Locked.Transport.natural
#print axioms Context.Locked.Transport.newest_eq
#print axioms Context.Locked.Transport.graph_eq
#print axioms Context.Locked.Transport.promote_eq
#print axioms Context.Locked.Transport.box_weak
#print axioms Context.Locked.Transport.move_intro
#print axioms Context.Locked.Transport.move_change
#print axioms Context.Locked.Transport.commonIso
#print axioms Context.Locked.Transport.common_promote
#print axioms Context.Locked.Transport.common_intro
#print axioms Context.Locked.Transport.common_change

#print axioms Context.StrictFlat.World.lock_twice
#print axioms Context.StrictFlat.World.under_twice
#print axioms Context.StrictFlat.World.under_key
#print axioms Context.StrictFlat.World.bind_pop
#print axioms Context.StrictFlat.World.bind_fresh
#print axioms Context.StrictFlat.World.eta
#print axioms Context.StrictFlat.World.graph_promote
#print axioms Context.StrictFlat.World.name_pull
#print axioms Context.StrictFlat.World.boxTy_pull
#print axioms Context.StrictFlat.World.promote_pull
#print axioms Context.StrictFlat.World.lift_pop
#print axioms Context.StrictFlat.World.lift_fresh
#print axioms Context.StrictFlat.World.include_change
#print axioms Context.StrictFlat.World.box_at
#print axioms Context.StrictFlat.World.recBox_beta
#print axioms Context.StrictFlat.World.recBox_pull

#print axioms Context.StrictFlat.World.name_twice
#print axioms Context.StrictFlat.World.separate_combine
#print axioms Context.StrictFlat.World.step_trivial
#print axioms Context.StrictFlat.World.forget_includeLocked
#print axioms Context.StrictFlat.World.recLocked_beta
#print axioms Context.StrictFlat.World.beta
#print axioms Context.StrictFlat.World.product_eta
#print axioms Context.StrictFlat.World.product_pull
#print axioms Context.StrictFlat.World.abstraction_pull
#print axioms Context.StrictFlat.World.scopeIso
#print axioms Context.StrictFlat.World.scopeIso_pop
#print axioms Context.StrictFlat.World.boxIso
#print axioms Context.StrictFlat.World.scopeIso_include

#print axioms Context.StrictFlat.World.Graph.unique
#print axioms Context.StrictFlat.World.run_indPath
#print axioms Context.StrictFlat.World.run_includeLocked
#print axioms Context.StrictFlat.World.check_boxAt
#print axioms Context.StrictFlat.World.check_jPull
#print axioms Context.StrictFlat.World.sound

#print axioms Context.StrictFlat.World.eval_subst
#print axioms Context.StrictFlat.World.restrict
#print axioms Context.StrictFlat.World.eval_extract
#print axioms Context.StrictFlat.World.extract_intro
#print axioms Context.StrictFlat.World.Closed.beta
#print axioms Context.StrictFlat.World.Closed.axiom5

#print axioms Context.StrictFlat.World.Bridge.weak
#print axioms Context.StrictFlat.World.Bridge.intro
#print axioms Context.StrictFlat.World.Bridge.agree
#print axioms Context.StrictFlat.World.Bridge.path_beta
#print axioms Context.StrictFlat.World.Bridge.readAt_intro
#print axioms Context.StrictFlat.World.Bridge.termPath
#print axioms Context.StrictFlat.World.Bridge.joint
#print axioms Context.StrictFlat.World.Bridge.live_joint

#print axioms Context.StrictFlat.World.BoxMap.eval_map
#print axioms Context.StrictFlat.World.Closed.typed
#print axioms Context.StrictFlat.World.Closed.models
#print axioms Context.StrictFlat.World.Closed.computed
#print axioms Context.StrictFlat.World.Closed.passed
#print axioms Context.StrictFlat.World.Closed.passes5
#print axioms Context.StrictFlat.World.Closed.axiom6
#print axioms Context.StrictFlat.World.Closed.axiom7
#print axioms Context.StrictFlat.World.Closed.internal_iff
#print axioms Context.StrictFlat.World.Closed.complete
#print axioms Context.StrictFlat.World.Closed.extend
#print axioms Context.StrictFlat.World.Closed.inhabit

#print axioms Context.StrictFlat.World.Closed.all_degrees
#print axioms Context.StrictFlat.World.Closed.covers_all
#print axioms Context.StrictFlat.World.Closed.test_of_lifts
#print axioms Context.StrictFlat.World.Closed.section_iff
#print axioms Context.StrictFlat.World.Closed.raw_tests_iff

#print axioms Context.StrictFlat.Unary.const_iso
#print axioms Context.StrictFlat.Unary.valid
#print axioms Context.StrictFlat.Unary.local_trivial
#print axioms Context.StrictFlat.Unary.local_tests
#print axioms Context.StrictFlat.Unary.extend
#print axioms Context.StrictFlat.Unary.predicate_small
#print axioms Context.StrictFlat.Unary.valid_beta
#print axioms Context.StrictFlat.Unary.decoded_trivial
#print axioms Context.StrictFlat.Unary.tests
#print axioms Context.StrictFlat.Unary.uniform
#print axioms Context.StrictFlat.Unary.relative

#print axioms Context.StrictFlat.Unary.predicate_input
#print axioms Context.StrictFlat.Unary.condition_select
#print axioms Context.StrictFlat.Unary.model_select
#print axioms Context.StrictFlat.Unary.apply_along
#print axioms Context.StrictFlat.Unary.quote_evidence
#print axioms Context.StrictFlat.Unary.eval_constant
#print axioms Context.StrictFlat.Unary.asMap_lambda
#print axioms Context.StrictFlat.Unary.lambda_at
#print axioms Context.StrictFlat.Unary.decoded
#print axioms Context.StrictFlat.Unary.mapped
#print axioms Context.StrictFlat.Unary.computes
#print axioms Context.StrictFlat.Unary.realizes
#print axioms Context.StrictFlat.Unary.specialize

#print axioms Context.StrictFlat.World.Closed.lifting
#print axioms Context.StrictFlat.World.Closed.assembleEquiv
#print axioms Context.StrictFlat.World.Closed.on_vertices
#print axioms Context.StrictFlat.World.Closed.coordinates_iff
#print axioms Context.StrictFlat.World.Closed.lift_all
#print axioms Context.StrictFlat.World.Closed.restrictLift_surjective
#print axioms Context.StrictFlat.World.Closed.tests_from_boxes
#print axioms Context.StrictFlat.World.Closed.mere_of_local
#print axioms Context.StrictFlat.World.Closed.mere_of_equiv
#print axioms Context.StrictFlat.Unary.mere
#print axioms Context.StrictFlat.Unary.witnessAt
#print axioms Context.StrictFlat.Unary.from_points
#print axioms Context.StrictFlat.Unary.byDescent

#print axioms Context.A2.Clipped.combine_split
#print axioms Context.A2.Clipped.rank_unique
#print axioms Context.A2.Clipped.rank_exists
#print axioms Context.A2.Clipped.pull
#print axioms Context.A2.Clipped.rank_square
#print axioms Context.A2.Clipped.identify
#print axioms Context.A2.Clipped.axiom7
#print axioms Context.A2.Clipped.same_test
#print axioms Context.A2.Clipped.shape_elab
#print axioms Context.A2.Clipped.named_elab
#print axioms Context.A2.Clipped.decodedIso
#print axioms Context.A2.Clipped.joint

open Lean in
run_meta do
  let env ← getEnv
  let localDecl := fun n => match env.getModuleIdxFor? n with
    | none => false
    | some i => (`TriangulatedModel).isPrefixOf env.header.moduleNames[i.toNat]!
  let names := env.constants.fold (fun acc n _ =>
    if localDecl n then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in TriangulatedModel."
  let tests : List (Name × List Name) := [
    (``Interval.fibrant, [``vertical_fibration, ``components_invert]),
    (``separate_maps, [``Represent.weak, ``cube_detection, ``Shape.retract]),
    (``simplex_maps, [``simplex_stability, ``Resolution.unit_weak]),
    (``dependentTranspose_forget, [``transpose_vertex, ``transpose_counit]),
    (``Identity.induction, [``Identity.refl_trivial, ``Identity.source_square, ``problem_trivial]),
    (``Identity.idToModal_refl, [``Identity.comparison_refl, ``endpoints_modal]),
    (``Universe.recognized, [``Universe.row_P, ``Universe.Split.choose,
      ``Universe.Split.weak_after_base_change, ``Universe.Split.retractMap_section]),
    (``Universe.relative, [``Universe.Align.names, ``Universe.Align.tags, ``Universe.Split.extend,
      ``Universe.Split.glue]),
    (``Universe.fibrant, [``Universe.relative, ``Universe.small_extend,
      ``fibration_of_small_tests]),
    (``Fibers.detects, [``Contracts.contract, ``Identity.source_square, ``Fibers.comparison]),
    (``Fibers.unique, [``Products.pulled_trivial, ``Contracts.extend_endpoint]),
    (``Universe.Equivalences.refl_map, [``Diagonal.beta, ``Universe.Maps.name_weak,
      ``Universe.Maps.idData]),
    (``Universe.univalence, [``Universe.Equivalences.target_trivial,
      ``trivialFibration_of_small_tests, ``Universe.small_equivalence_extension,
      ``Universe.relative, ``Universe.fibrant, ``Fibers.detects, ``Fibers.relative,
      ``Diagonal.J, ``Diagonal.weak]),
    (``Universe.Cumulative.promote_pullback, [``Universe.Cumulative.classify_raised,
      ``Universe.recognized]),
    (``Universe.HasCode.pi, [``Universe.small_of_sections, ``Products.fibration]),
    (``Universe.HasCode.stable_diagonal, [``Universe.small_ihom, ``Identity.stable_refl,
      ``Identity.source_square]),
    (``Modal.sharpStable, [``Modal.finite_products, ``Modal.sharp_fibration]),
    (``Modal.named_anodyne, [``Modal.atParameter, ``Universe.Split.weak_after_base_change]),
    (``Modal.substitute, [``Modal.comparison_square, ``Universe.Split.intersection]),
    (``Universe.small_replacement, [``Universe.Ambient.lift, ``Universe.Ambient.small,
      ``Universe.Local.models, ``Universe.Local.restore, ``Universe.Local.extend_code]),
    (``Modal.flat_code, [``Universe.small_replacement, ``Modal.decode, ``Modal.flat_bounded]),
    (``Modal.flat_sharp, [``Modal.small_anodyne, ``Modal.sharpStable]),
    (``Simplicial.glue, [``Simplicial.pull, ``Simplicial.along_fibration]),
    (``Simplicial.embedded, [``Simplicial.comparable_chain, ``Simplicial.pre_iso]),
    (``Universe.Equivalences.reindexed, [``Universe.small_isEquiv, ``Universe.Maps.hasCode]),
    (``Simplicial.criterion, [``Simplicial.finite, ``Simplicial.chain, ``Simplicial.union_pushout,
      ``Simplicial.glue, ``Simplicial.embedded, ``simplex_stability]),
    (``Flat.internal_out, [``Simplicial.criterion, ``Simplicial.mixed_restrict, ``Fibers.detects]),
    (``Flat.discrete_internal, [``discrete_iff, ``Flat.constant_eq, ``Fibers.detects]),
    (``Flat.internal6, [``separate_maps, ``Flat.invariant, ``Fibers.detects]),
    (``Flat.axiom7, [``simplex_maps, ``Flat.push_into, ``Fibers.detects]),
    (``Simplicial.Test.reflection_iff, [``Simplicial.presentation, ``Simplicial.pulled,
      ``Simplicial.Test.detection, ``Simplicial.Test.to_simp, ``Simplicial.Test.trivial,
      ``Simplicial.criterion, ``Fibers.detects]),
    (``Simplicial.Test.contractible, [``Fibers.relative, ``Products.relift]),
    (``Simplicial.Test.coded, [``Simplicial.Test.small, ``Universe.small_isEquiv,
      ``Universe.recognized]),
    (``Chain.restrict_fib, [``Chain.Image.refine_image, ``Chain.read_simplex,
      ``Chain.match_restrict, ``pushout_trivial]),
    (``Reflect.classified, [``Reflect.small, ``Chain.reedy, ``Universe.recognized]),
    (``Reflect.Codes.recognize, [``Reflect.classified_iff, ``Reflect.natural, ``Fibers.detects]),
    (``Reflect.Codes.decode_reflect, [``Reflect.change_square, ``Reflect.Codes.image_square]),
    (``Reflect.Codes.simplicial, [``Reflect.Codes.restore, ``Universe.small_equivalence_extension,
      ``Reflect.Codes.transfer, ``Fibers.relative, ``Universe.relative, ``Simplicial.Test.to_simp]),
    (``Reflect.Codes.hat_universal, [``Reflect.Codes.simplicial, ``Simplicial.mapping_out]),
    (``Reflect.relative7, [``Reflect.relative_unit_iso, ``Represent.weak, ``Flat.invariant]),
    (``Transpose.dependent, [``Transpose.small, ``Universe.small_of_sections]),
    (``Transpose.axiom8, [``transpose, ``Flat.extend, ``Flat.internal]),
    (``Context.Locked.onPaths_weak, [``Modal.Paths.endpoints_weak, ``Identity.refl_trivial,
      ``Universe.Split.weak_after_base_change]),
    (``Context.Locked.smallAxiom3, [``Modal.Paths.comparison, ``Modal.Paths.internal,
      ``Fibers.detects, ``Modal.smallFactor]),
    (``Context.Locked.smallIsEquiv_bounded, [``Universe.small_isEquiv, ``Modal.decode]),
    (``Context.Locked.applyPath_pull, [``Context.Locked.pathName_subst, ``Context.Family.identity_pull]),
    (``Crisp.point_action, [``Crisp.direct_natural, ``Crisp.computes, ``Crisp.commute, ``compare_right]),
    (``Crisp.axiom8, [``Crisp.point_action, ``Crisp.lift, ``Fibers.unique]),
    (``Crisp.apply_intro, [``Crisp.forward_beta, ``Context.Locked.introAt]),
    (``Crisp.axiom8_adjunction, [``Crisp.powerAdj, ``Crisp.cylinder_square, ``Crisp.tiny]),
    (``Crisp.Generic.represents, [``Crisp.change_square, ``Crisp.R_code, ``Transpose.small]),
    (``Crisp.Generic.pulled_counit, [``Crisp.counit_left, ``Crisp.change_first]),
    (``Crisp.Generic.proof_pull, [``Crisp.witness_pull, ``Crisp.Generic.parameter_pull, ``Crisp.point_action]),
    (``Crisp.Generic.equivalence, [``Crisp.contractible, ``Crisp.maps_code, ``Fibers.unique, ``Modal.smallFactor]),
    (``Crisp.proof_code, [``Universe.small_isEquiv, ``Crisp.factor_bound, ``Crisp.P_fib]),
    (``Crisp.Tests.rule5, [``Crisp.Tests.relative5, ``Crisp.Tests.step, ``Crisp.Tests.at_row, ``Crisp.Tests.line_eq]),
    (``Crisp.Tests.rule6, [``Crisp.Tests.relative6, ``Crisp.Tests.row_test, ``Crisp.Tests.comparison, ``Crisp.Tests.row_weak]),
    (``Crisp.Tests.rule7, [``Crisp.Tests.evaluated, ``Reflect.relative_unit_iso, ``Crisp.Tests.invariant]),
    (``Crisp.Tests.all_fib, [``Crisp.Tests.all]),
    (``Crisp.Tests.cube_code, [``Crisp.Tests.all_small, ``Universe.small_sections, ``Crisp.Tests.shape_fib]),
    (``Crisp.Tests.simplex_code, [``Crisp.Tests.all_small, ``Reflect.family_code, ``Crisp.Tests.all_fib]),
    (``Crisp.Tests.premise_code, [``Universe.small_isEquiv, ``Crisp.Tests.axis_code]),
    (``Crisp.Tests.implication6, [``Crisp.Tests.rule6, ``Context.Locked.boundedFactor]),
    (``Crisp.Spec.counits, [``Crisp.transpose, ``Crisp.tiny]),
    (``Crisp.Spec.computes, [``Crisp.computes, ``Crisp.point_action]),
    (``Crisp.Spec.satisfies_good, [``Crisp.Spec.candidate_local, ``Crisp.Spec.invertible, ``Products.abstraction_over]),
    (``Crisp.Spec.invertible, [``Crisp.Spec.Local.boxed, ``Crisp.Spec.Local.power, ``Crisp.Tests.row_extension]),
    (``Crisp.Spec.Selection.good, [``Crisp.Spec.Selection.value_square, ``Crisp.Generic.pulled]),
    (``Crisp.Spec.Package.proof_fib, [``Crisp.Spec.pi_fib, ``Context.RowProducts.preserves]),
    (``Crisp.Spec.Package.closed, [``Crisp.Spec.Package.introduction, ``Crisp.Spec.satisfies_good, ``Crisp.Spec.Selection.good, ``Context.Locked.lam]),
    (``Crisp.Spec.Package.tuple_counit, [``Crisp.Spec.choose_counit, ``Crisp.Spec.Package.tuple_projection]),
    (``Crisp.Spec.Package.applied_pull, [``Crisp.Spec.Package.beta, ``Context.Locked.app_beta]),
    (``Crisp.Spec.Package.stable, [``Crisp.Spec.Package.rows, ``Universe.Split.trivial]),
    (``Simplicial.Relative.criterion, [``Simplicial.Relative.glue, ``Simplicial.Relative.from_cover, ``Reflect.relative_unit_iso]),
    (``Simplicial.Relative.glue, [``Simplicial.Relative.glue_fib, ``Simplicial.Relative.map_weak]),
    (``Simplicial.Relative.eliminate, [``Simplicial.Relative.lift, ``Simplicial.Relative.along_iso]),
    (``Simplicial.Family.internal, [``Simplicial.Family.to_simp, ``Fibers.detects, ``Simplicial.Family.trivial_of_local]),
    (``Simplicial.Family.to_simp, [``Simplicial.Family.apply_ext, ``Simplicial.Family.of_rlp, ``Simplicial.presentation]),
    (``Simplicial.Family.trivial_of_local, [``Simplicial.Relative.eliminate, ``Reflect.pull]),
    (``Simplicial.Family.contractible, [``Fibers.relative, ``Products.relift]),
    (``Simplicial.Family.coded, [``Universe.small_isEquiv, ``Universe.small_pi, ``Simplicial.Family.fibration]),
    (``Reflect.internal_localization, [``Simplicial.Family.internal, ``Reflect.localized, ``Reflect.relative_test]),
    (``Reflect.enriched, [``Reflect.mixed_mono, ``Reflect.family_lifts, ``Chain.restrict_fib]),
    (``Reflect.induction, [``Reflect.relative_unit_iso, ``Reflect.strict_lift, ``Reflect.image_path]),
    (``Reflect.image_path, [``Reflect.trivial_boundary, ``Identity.data, ``endpoints_post]),
    (``Reflect.Model.structureOn, [``Reflect.Model.factor, ``Reflect.Model.unchanged, ``Reflect.Model.acyclic_wfs]),
    (``Reflect.Model.left, [``Reflect.Model.criterion, ``Reflect.Model.equivalences, ``Reflect.Model.structureOn]),
    (``Reflect.Model.right_proper, [``Reflect.Model.stable, ``Reflect.Model.simplices_proper, ``Chain.restrict_fib]),
    (``Simplicial.Family.substituted, [``Simplicial.Family.of_local, ``Simplicial.Family.change_comparison, ``Simplicial.Family.exists_at]),
    (``Simplicial.Family.change_comparison, [``Simplicial.Family.transport, ``Simplicial.Family.extends_iff, ``Simplicial.Family.apply_ext]),
    (``Context.Family.isSimp_contractible, [``Simplicial.Family.proof_contractible, ``Fibers.unique, ``Context.Family.isSimp_iff]),
    (``Context.Family.insertion_iff, [``Reflect.local_iff, ``Context.Family.isSimp_iff]),
    (``Context.Reflection.solution, [``Reflect.strict_lift, ``Reflect.image_path, ``Context.Family.from_vertical, ``Context.Family.insertion_iso]),
    (``Context.Reflection.beta, [``Context.Reflection.entry_exit, ``Context.Reflection.compute_left, ``Context.Reflection.compute_right]),
    (``Context.Reflection.elim_pull, [``Context.Reflection.exit_pull, ``Context.Reflection.label_pull, ``Products.universal]),
    (``Context.Reflection.beta_pull, [``Context.Reflection.entry_pull, ``Context.Reflection.label_pull, ``Context.Reflection.solution]),
    (``Simplicial.Codes.simplicial, [``Simplicial.Codes.left_trivial, ``Simplicial.Codes.right_trivial, ``Reflect.Codes.simplicial]),
    (``Simplicial.Codes.recognize, [``Simplicial.Family.substituted, ``Reflect.localized, ``Universe.recognized]),
    (``Context.SimplicialUniverse.simplicial, [``Simplicial.Codes.simplicial, ``Context.SimplicialUniverse.constant, ``Context.Family.isSimp_iff]),
    (``Context.SimplicialUniverse.terms, [``Context.Family.pack, ``Context.Family.second_beta, ``Context.SimplicialUniverse.classifier_square]),
    (``Context.SimplicialUniverse.classified, [``Simplicial.Codes.named, ``Context.SimplicialUniverse.forget_point, ``Context.SimplicialUniverse.point_ofPoint]),
    (``Context.SimplicialUniverse.decoded_reflection, [``Simplicial.Codes.hat_square, ``Reflect.Codes.image_square, ``Simplicial.Codes.fromUnit_over]),
    (``Reflect.Model.pi, [``Products.extend, ``Reflect.Model.stable, ``Universe.Split.change_square]),
    (``Reflect.Model.identity, [``Reflect.Model.exponent, ``Reflect.Model.mixed_right, ``Reflect.Model.pull]),
    (``HomotopyPushout.stable, [``HomotopyPushout.in_fibration, ``HomotopyPushout.Sharp.change, ``Universe.Split.act_square]),
    (``HomotopyPushout.bounded_sum, [``HomotopyPushout.remaining_mono, ``HomotopyPushout.glue_cube, ``HomotopyPushout.tensor_sharp, ``HomotopyPushout.raw_small, ``HomotopyPushout.models, ``Universe.Ambient.upgrade]),
    (``HomotopyPushout.gluePath_value, [``HomotopyPushout.start, ``HomotopyPushout.finish, ``HomotopyPushout.curve_eq, ``HomotopyPushout.at_end]),
    (``HomotopyPushout.geometric, [``HomotopyPushout.raw_sharp, ``HomotopyPushout.stable, ``Universe.Split.glue, ``Universe.Split.intersection]),
    (``HomotopyPushout.geometric_witness, [``HomotopyPushout.Section.restrict_trivial, ``HomotopyPushout.Section.sharp_product, ``Fibers.detects]),
    (``HomotopyPushout.presentation, [``HomotopyPushout.triples, ``HomotopyPushout.triples_ext, ``HomotopyPushout.sub_pushout, ``HomotopyPushout.cylinder_end]),
    (``HomotopyPushout.eliminate, [``HomotopyPushout.geometric, ``HomotopyPushout.surjective, ``HomotopyPushout.triples]),
    (``HomotopyPushout.Transport.carry, [``HomotopyPushout.Transport.origin_trivial, ``Contracts.src_trivial]),
    (``HomotopyPushout.Transport.action, [``HomotopyPushout.Transport.Route.free_square, ``HomotopyPushout.Transport.Route.constantPath_trivial]),
    (``HomotopyPushout.Transport.action_reindexed, [``HomotopyPushout.Transport.Route.trivial, ``Universe.Split.weak_after_base_change]),
    (``HomotopyPushout.Transport.equality_square, [``HomotopyPushout.Transport.fixed_data, ``Identity.data]),
    (``HomotopyPushout.Transport.apd_beta, [``HomotopyPushout.Transport.section_refl, ``HomotopyPushout.Transport.section_boundary]),
    (``HomotopyPushout.Branches.equivalence, [``HomotopyPushout.geometric, ``HomotopyPushout.Branches.rearrange_iso, ``HomotopyPushout.Section.post_weak, ``HomotopyPushout.Transport.action_weak, ``Fibers.detects]),
    (``HomotopyPushout.Branches.witnesses, [``HomotopyPushout.Family.applyMap_weak, ``HomotopyPushout.Branches.transfer_change, ``Fibers.unique]),
    (``HomotopyPushout.Branches.transfer_change, [``HomotopyPushout.Branches.tube_change, ``HomotopyPushout.Branches.unpack_change, ``HomotopyPushout.Branches.unpack_injective]),
    (``HomotopyPushout.Branches.lift_value, [``HomotopyPushout.restrict_track, ``HomotopyPushout.Branches.unpack_evaluated]),
    (``HomotopyPushout.Branches.transported, [``HomotopyPushout.Family.applyMap_value, ``HomotopyPushout.Transport.fixed_data, ``HomotopyPushout.Branches.action_value]),
    (``HomotopyPushout.Substitution.pull, [``HomotopyPushout.Substitution.cylinder_iso, ``HomotopyPushout.stable, ``HomotopyPushout.triples]),
    (``HomotopyPushout.Substitution.path_project, [``HomotopyPushout.Substitution.to_path, ``HomotopyPushout.cyl_image]),
    (``HomotopyPushout.Motive.classified, [``HomotopyPushout.Motive.represents, ``Simplicial.Test.natural]),
    (``HomotopyPushout.Spans.all_spans, [``HomotopyPushout.Spans.cartesian, ``HomotopyPushout.Spans.map_value, ``Universe.Maps.Data.beta]),
    (``HomotopyPushout.Spans.pushout, [``HomotopyPushout.bounded_sum, ``HomotopyPushout.Codes.witness, ``HomotopyPushout.Rule.simultaneous_beta, ``HomotopyPushout.Branches.equivalence]),
    (``HomotopyPushout.Spans.witnesses, [``HomotopyPushout.Branches.witnesses, ``Products.relift]),
    (``HomotopyPushout.Rule.gluing_compute, [``HomotopyPushout.gluePath_value, ``Products.beta]),
    (``HomotopyPushout.VariableGlue.cone_path, [``HomotopyPushout.VariableGlue.map_tube, ``HomotopyPushout.Substitution.path_value]),
    (``HomotopyPushout.VariableGlue.at_chosen, [``HomotopyPushout.VariableGlue.map_chosen, ``HomotopyPushout.VariableGlue.map_natural]),
    (``HomotopyPushout.Branches.at_point, [``HomotopyPushout.Section.restrict_at, ``HomotopyPushout.Branches.comparison_weak, ``HomotopyPushout.Branches.rearrange_iso]),
    (``HomotopyPushout.VariableGlue.term, [``HomotopyPushout.VariableGlue.below, ``HomotopyPushout.VariableGlue.at_chosen, ``HomotopyPushout.Branches.inhabit, ``HomotopyPushout.VariableGlue.selected_path]),
    (``HomotopyPushout.VariableGlue.selected_trivial, [``HomotopyPushout.Branches.at_point, ``Fibers.unique, ``Products.pulled_trivial]),
    (``HomotopyPushout.VariableGlue.SplitRule.term, [``Context.Family.pack, ``Context.Family.lam, ``HomotopyPushout.VariableGlue.selected_inhabited]),
    (``HomotopyPushout.VariableGlue.SplitRule.change, [``Context.Family.pack_pull]),
    (``HomotopyPushout.Primitive.beta, [``Context.Family.app_beta, ``HomotopyPushout.VariableGlue.SplitRule.term]),
    (``HomotopyPushout.Primitive.fst_value, [``Context.Family.first_pull, ``Context.Family.first_beta]),
    (``HomotopyPushout.Primitive.snd_value, [``Context.Family.second_pull, ``Context.Family.second_beta]),
    (``HomotopyPushout.Primitive.operation_change, [``Context.Family.lam_pull, ``Context.Family.lift_coord]),
    (``Context.Arrows.terms, [``Context.Family.eta, ``Context.Family.beta, ``Universe.Maps.Data.classify_iff]),
    (``Context.Arrows.cartesian, [``Context.Arrows.read_natural, ``Universe.Maps.result_natural, ``Context.Arrows.terms]),
    (``HomotopyPushout.Primitive.Inputs.cartesian, [``Context.Arrows.cartesian, ``HomotopyPushout.Primitive.Inputs.ext, ``HomotopyPushout.Primitive.Inputs.insert_exists]),
    (``HomotopyPushout.Primitive.Inputs.beta, [``Context.Family.lam, ``HomotopyPushout.VariableGlue.SplitRule.term]),
    (``HomotopyPushout.Primitive.Inputs.grouped, [``HomotopyPushout.Primitive.beta, ``HomotopyPushout.Primitive.Inputs.apply_curried]),
    (``HomotopyPushout.Primitive.Inputs.evaluate_change, [``HomotopyPushout.Primitive.Inputs.insert_change]),
    (``Identity.tag_square, [``Identity.trace_end, ``Identity.trace_base, ``Identity.pack_exists]),
    (``Products.comparison_square, [``Products.universal, ``Products.comparison_lift]),
    (``Context.Family.piTag_square, [``Products.comparison_square, ``Context.Family.input_square]),
    (``Context.Family.piValue_beta, [``Products.compareArg_ev]),
    (``HomotopyPushout.Primitive.Constructors.application_value, [``Context.Family.body_change, ``Context.Family.beta]),
    (``HomotopyPushout.Primitive.Constructors.glue_square, [``Identity.tag_square, ``Context.Family.piTag_square, ``HomotopyPushout.Primitive.Constructors.application_value]),
    (``HomotopyPushout.Primitive.Constructors.trace, [``HomotopyPushout.Rule.Term.split_beta, ``Identity.tag_trace, ``HomotopyPushout.gluePath_value]),
    (``HomotopyPushout.Primitive.Motives.square, [``Products.comparison_square]),
    (``HomotopyPushout.Primitive.Motives.evaluate, [``Products.compareArg_ev]),
    (``HomotopyPushout.Primitive.Motives.joint_iso, [``HomotopyPushout.Primitive.Constructors.glue_square, ``HomotopyPushout.Primitive.Motives.square]),
    (``HomotopyPushout.Primitive.Motives.selected_iso, [``HomotopyPushout.Primitive.Motives.e_chosen]),
    (``HomotopyPushout.Primitive.Motives.proves, [``Context.Family.app_beta, ``HomotopyPushout.VariableGlue.selected_inhabited]),
    (``HomotopyPushout.Primitive.Motives.pushElim, [``HomotopyPushout.Primitive.Constructors.glue, ``HomotopyPushout.Primitive.Motives.witness, ``Context.Family.lam, ``Context.Family.pack]),
    (``HomotopyPushout.Primitive.Motives.first, [``HomotopyPushout.Primitive.Inputs.applyAt_beta, ``Context.Family.first_beta]),
    (``HomotopyPushout.Primitive.Motives.second, [``HomotopyPushout.Primitive.Inputs.applyAt_beta, ``Context.Family.second_beta]),
    (``Context.Arrows.classify_change, [``Universe.Maps.Data.classify_iff, ``Context.Family.body_change, ``Universe.Maps.result_natural]),
    (``Context.OpenSpan.pushout_change, [``Context.Arrows.classify_change, ``HomotopyPushout.Spans.pushout]),
    (``Context.OpenSpan.left_change, [``Context.Arrows.classify_change, ``HomotopyPushout.Primitive.Constructors.left]),
    (``Context.OpenSpan.right_change, [``Context.Arrows.classify_change, ``HomotopyPushout.Primitive.Constructors.right]),
    (``Context.OpenSpan.primitive_change, [``HomotopyPushout.Primitive.Motives.pushElim]),
    (``Context.OpenSpan.instance_change, [``HomotopyPushout.Primitive.Motives.beta, ``Context.OpenSpan.name_change]),
    (``Context.OpenSpan.change_first, [``HomotopyPushout.Primitive.Motives.first]),
    (``Context.OpenSpan.change_second, [``HomotopyPushout.Primitive.Motives.second]),
    (``Context.Russell.Elab.openPushout, [``Context.OpenSpan.pushout, ``Context.OpenSpan.primitive, ``Context.OpenSpan.applied]),
    (``Context.Russell.Elab.forget, [``Context.RawPush.push_app]),
    (``Context.Locked.Mapping.action_beta, [``Context.Locked.graph_promote, ``Context.RowProducts.solve_top]),
    (``Context.Locked.Mapping.action_change, [``Context.RowProducts.solve_subst, ``Context.Family.lam_pull, ``Context.Locked.lift_newest]),
    (``Context.Locked.out_beta, [``Context.ModeAction.transpose, ``Context.Locked.expose]),
    (``Context.Locked.flatPathMap_pull, [``Context.Locked.pathName_subst, ``Context.Family.lam_pull]),
    (``Context.Russell.Elab.outBeta, [``Context.Locked.out_beta]),
    (``Context.Russell.Elab.mapFlatBeta, [``Context.Locked.Mapping.action_beta]),
    (``Context.Russell.Elab.flatAction, [``Context.Locked.smallAxiom3, ``Context.Locked.axiom3, ``Context.Locked.onPaths_weak]),
    (``Context.Russell.Elab.flatPathBeta, [``Context.Locked.apply_refl, ``RSTT.FlatParameters.pathMapBeta]),
    (``Context.Russell.Elab.forget, [``RSTT.FlatParameters.pathMapTyped]),
    (``Context.Presents.evaluate, [``Products.compareArg_ev]),
    (``Context.A8.realizes, [``Context.Presents.term_beta, ``Crisp.counit, ``Context.Family.beta]),
    (``Context.A8.eps_change, [``Context.A8.parameter_change]),
    (``Context.FiberMap.image_eq, [``Context.Locked.Mapping.body_change, ``Context.FiberMap.generic_applied]),
    (``Context.A8.action_body, [``Context.FiberMap.image_eq]),
    (``Context.A8.action_beta, [``Context.Locked.Mapping.action_beta, ``Context.FiberMap.apply]),
    (``Context.A8.equivalent, [``Context.FiberMap.action_beta, ``Crisp.point_action, ``Fibers.detects]),
    (``Context.A8.contractible, [``Fibers.unique, ``Context.A8.after_weak]),
    (``Context.A8.via_counit, [``Crisp.Generic.pulled_counit, ``Context.A8.counit_beta]),
    (``Context.A8.domainPresentation, [``Context.A8.cancel, ``Context.Presents.function]),
    (``Context.A8.codomainPresentation, [``Context.A8.powerAt, ``Context.Presents.function]),
    (``Context.A8.split_beta, [``Context.Presents.term_beta, ``Context.A8.underlying_beta]),
    (``Context.Russell.Elab.tinyAction, [``Context.Russell.Elab.mapFlat, ``Context.Russell.Elab.tinyUnderlying]),
    (``Context.Russell.Elab.tinyProof, [``Context.A8.induced_body, ``Context.A8.equivalent, ``Context.A8.contractible]),
    (``Context.Russell.CrispPair.result, [``Context.Russell.Elab.read, ``Context.Russell.Elab.tinyType, ``Context.Russell.Elab.tinyProof]),
    (``Context.Russell.Elab.forget, [``RSTT.FlatParameters.ordinaryAction, ``RSTT.FlatParameters.axiom8Typed]),
    (``Context.Family.ap_pull, [``Context.Family.ind_pull, ``Context.Family.basedLift_proj]),
    (``Context.FunctionPath.change, [``Context.Family.ap_pull, ``Context.Locked.Mapping.read_change]),
    (``Context.Russell.Elab.apRefl, [``Context.Family.ap_refl, ``Context.Russell.Elab.ap]),
    (``Context.Russell.Elab.expandPath, [``Context.Family.app_beta, ``Context.Russell.Elab.expand]),
    (``Context.Russell.Elab.convertPath, [``Context.Russell.Elab.conv, ``RSTT.FlatParameters.Conv.beta]),
    (``HomotopyPushout.Binary.sharp_raw, [``HomotopyPushout.glue, ``HomotopyPushout.Binary.sharp_void]),
    (``HomotopyPushout.Binary.small, [``HomotopyPushout.small_glue, ``HomotopyPushout.coded]),
    (``HomotopyPushout.Binary.trivial, [``HomotopyPushout.Binary.component, ``HomotopyPushout.Binary.recover, ``HomotopyPushout.Section.extend]),
    (``HomotopyPushout.Binary.witness, [``HomotopyPushout.Binary.trivial, ``Fibers.detects]),
    (``HomotopyPushout.Binary.stable_below, [``HomotopyPushout.Binary.selected, ``HomotopyPushout.Binary.inl_change, ``HomotopyPushout.Binary.inr_change, ``HomotopyPushout.stable]),
    (``HomotopyPushout.Binary.Rule.exists_witness, [``HomotopyPushout.Binary.Rule.chosen_l, ``HomotopyPushout.Binary.Rule.chosen_r, ``HomotopyPushout.Binary.restrict_at, ``HomotopyPushout.Binary.stable_below]),
    (``HomotopyPushout.Binary.Rule.apply_beta, [``Context.Family.app_beta, ``HomotopyPushout.Binary.Rule.exists_witness]),
    (``HomotopyPushout.Binary.Rule.change, [``Context.Family.pack_pull]),
    (``HomotopyPushout.Binary.Universal.apply_beta, [``Context.Family.beta, ``HomotopyPushout.Binary.Rule.term]),
    (``HomotopyPushout.Binary.Universal.proof_change, [``HomotopyPushout.Binary.Rule.proof_beta, ``HomotopyPushout.Binary.Universal.name_change]),
    (``HomotopyPushout.Binary.Universal.next_value, [``HomotopyPushout.Binary.Rule.tail_beta, ``HomotopyPushout.Binary.Universal.apply_beta]),
    (``HomotopyPushout.Binary.Universal.left_eval, [``HomotopyPushout.Binary.Universal.read_left, ``HomotopyPushout.Binary.Universal.app_presented, ``Context.FunctionPath.body_change, ``Context.Presents.term_beta]),
    (``HomotopyPushout.Binary.Universal.right_eval, [``HomotopyPushout.Binary.Universal.read_right, ``HomotopyPushout.Binary.Universal.app_presented, ``Context.FunctionPath.body_change, ``Context.Presents.term_beta]),
    (``Context.Russell.Elab.sumEvidence, [``Context.Russell.Elab.sumElim, ``Context.Russell.Elab.sumApply, ``Context.Russell.Elab.snd]),
    (``Context.Russell.Elab.sumInputs, [``Context.Russell.Elab.sumLeftFn, ``Context.Russell.Elab.sumRightFn, ``Context.Russell.Elab.atArgument, ``Context.Russell.Elab.sumLeft, ``Context.Russell.Elab.sumRight]),
    (``Context.Russell.Elab.openSum, [``Context.Russell.Elab.sum, ``Context.Russell.Elab.decode]),
    (``Truncation.inclusion_fib, [``Truncation.mono_factor, ``Truncation.fibration_of_rows]),
    (``Truncation.trivial, [``Truncation.trivial_cover, ``Truncation.cover_simplex, ``Contracts.sound]),
    (``Truncation.weak_at, [``Truncation.compare, ``Truncation.contract_sections, ``Truncation.trivial, ``Products.pulled_trivial]),
    (``Truncation.along_epi, [``Truncation.weak_at, ``Truncation.epi_of_pullback, ``Fibers.detects]),
    (``Truncation.Rule.exists_witness, [``Truncation.Rule.cover, ``Truncation.Rule.unit_unique, ``Truncation.along_epi]),
    (``Truncation.Rule.apply_beta, [``Context.FiberMap.apply, ``Truncation.Rule.exists_witness]),
    (``Truncation.Rule.term, [``Truncation.proof, ``Truncation.Rule.abstraction, ``Truncation.Rule.mapTerm, ``Context.Family.pack]),
    (``Truncation.Universal.apply_beta, [``Context.Family.app_beta, ``Truncation.Rule.term]),
    (``Truncation.Universal.eval_unit, [``Context.Family.app_beta, ``Truncation.Universal.projected, ``Truncation.Universal.map_beta]),
    (``Truncation.Universal.unit_change, [``Context.Family.lam_pull, ``Context.Locked.lam_of_variables]),
    (``Context.Russell.Elab.truncApply, [``Context.Russell.Elab.truncElim, ``Context.Russell.Elab.app, ``Context.RawTrunc.result_eq, ``Truncation.Universal.applied_eq]),
    (``Context.Russell.Elab.truncEvidence, [``Context.Russell.Elab.truncApply, ``Context.Russell.Elab.snd, ``Truncation.Universal.laws_beta]),
    (``Context.Russell.Elab.truncInput, [``Context.Russell.Elab.truncFn, ``Context.Russell.Elab.truncMap, ``Context.Russell.Elab.atArgument]),
    (``Context.Russell.constants, [``Context.Russell.Elab.basic, ``Context.Russell.Elab.pushElim, ``Context.Russell.Elab.sumElim, ``Context.Russell.Elab.truncElim]),
    (``Truncation.detects, [``Truncation.trivial, ``Truncation.from_mere, ``Contracts.extend_endpoint, ``Products.pulled_trivial]),
    (``Truncation.Universal.detects, [``Truncation.Universal.induced_eq, ``Truncation.Universal.compute, ``Truncation.detects]),
    (``Truncation.Universal.mere_after, [``Truncation.Universal.idempotent, ``Truncation.Universal.detects]),
    (``Context.Family.unquoteTerm_pull, [``Context.Family.quoteTerm_pull, ``Context.Family.quote_unquote]),
    (``Context.Russell.Elab.code_iff, [``Context.Russell.Elab.encodeTerm, ``Context.Russell.Elab.decodeTerm, ``Context.Family.unquote_quote]),
    (``Context.Russell.Elab.intoTrunc, [``Context.Russell.Elab.truncInput, ``Context.Russell.Elab.encodeTerm]),
    (``Context.Russell.Elab.intoSum, [``Context.Russell.Elab.sumInputs, ``Context.Russell.Elab.encodeTerm]),
    (``Context.Russell.unit_or_empty, [``Context.Russell.Elab.sumLeftFn, ``Context.Russell.Elab.truncInput, ``Context.Russell.Elab.encodeTerm, ``Context.Russell.Elab.star, ``Context.Russell.Elab.void]),
    (``Context.Locked.Transport.natural, [``Context.Locked.Transport.raw_square, ``Context.Locked.Transport.raw_coord, ``Context.Locked.Transport.raw_projection]),
    (``Context.Locked.Transport.graph_eq, [``Context.Locked.Transport.raw_coord, ``Context.Locked.Transport.raw_projection]),
    (``Context.Locked.Transport.box_weak, [``Context.Locked.Transport.promote_eq, ``Context.Locked.promote_trivial]),
    (``Context.Locked.Transport.move_intro, [``Context.Locked.Transport.change_intro]),
    (``Context.Locked.Transport.common_promote, [``Context.Locked.Transport.project_intro, ``Context.Locked.Transport.project_square, ``Context.Locked.Transport.raw_coord]),
    (``Context.Locked.Transport.common_intro, [``Context.Locked.Transport.project_intro]),
    (``Context.Locked.Transport.common_change, [``Context.Locked.Transport.commonValue, ``Context.Locked.Transport.rebase]),
    (``Context.StrictFlat.World.under_twice, [``Context.StrictFlat.World.natural, ``Context.StrictFlat.World.unit_locked, ``Context.StrictFlat.left_unit]),
    (``Context.StrictFlat.World.bind_fresh, [``Context.Locked.pair_newest]),
    (``Context.StrictFlat.World.eta, [``Context.StrictFlat.World.scope_ext, ``Context.StrictFlat.World.bind_fresh, ``Context.StrictFlat.World.bind_pop]),
    (``Context.StrictFlat.World.name_pull, [``Context.StrictFlat.World.compare_under]),
    (``Context.StrictFlat.World.lift_fresh, [``Context.StrictFlat.World.lift_coord]),
    (``Context.StrictFlat.World.box_at, [``Context.StrictFlat.World.graph_promote, ``Context.Locked.pair_coord]),
    (``Context.StrictFlat.World.recBox_beta, [``Context.RowProducts.solve_top]),
    (``Context.StrictFlat.World.recBox_pull, [``Context.RowProducts.solve_subst, ``Context.StrictFlat.World.nameChange]),
    (``Context.StrictFlat.World.name_twice, [``Context.StrictFlat.World.twice, ``Context.ModeAction.transpose_comp]),
    (``Context.StrictFlat.World.recLocked_beta, [``Context.StrictFlat.World.separate_combine, ``Context.StrictFlat.World.combine_separate, ``Context.RowProducts.solve_top]),
    (``Context.StrictFlat.World.product_pull, [``Context.StrictFlat.World.nameChange]),
    (``Context.StrictFlat.World.abstraction_pull, [``Context.StrictFlat.World.nameChange]),
    (``Context.StrictFlat.World.scopeIso_include, [``Context.Locked.Transport.project_intro, ``Context.Locked.Transport.raw_square]),
    (``Context.StrictFlat.World.sound, [``Context.StrictFlat.World.check_boxAt, ``Context.StrictFlat.World.box_at, ``Context.StrictFlat.World.recBox_beta, ``Context.StrictFlat.World.recLocked_beta]),
    (``Context.StrictFlat.World.sound, [``Context.StrictFlat.World.check_jPull, ``Context.Family.basedJ_pull, ``Context.Family.basedJ_beta]),
    (``Context.StrictFlat.World.sound, [``Context.StrictFlat.World.check_freshBind, ``Context.StrictFlat.World.bind_fresh, ``Context.StrictFlat.World.check_underTwice, ``Context.StrictFlat.World.under_twice]),
    (``Context.StrictFlat.World.sound, [``Context.StrictFlat.World.check_modalLamPull, ``Context.StrictFlat.World.abstraction_pull, ``Context.StrictFlat.World.check_lamPull, ``Context.Family.lam_pull, ``Context.Family.sum_eta]),
    (``Context.StrictFlat.World.run_indPath, [``Context.StrictFlat.World.run_of, ``Context.StrictFlat.World.Graph.unique, ``Context.Family.basedJ]),
    (``Context.StrictFlat.World.eval_extract, [``Context.StrictFlat.World.target_eq, ``Context.StrictFlat.World.run_recBox]),
    (``Context.StrictFlat.World.Closed.beta, [``Context.StrictFlat.World.extract_include, ``Context.StrictFlat.World.recBox_beta, ``Context.StrictFlat.World.forget_name]),
    (``Context.StrictFlat.World.Closed.axiom5, [``Context.StrictFlat.World.Closed.beta]),
    (``Context.StrictFlat.World.restrict, [``Context.StrictFlat.World.sound, ``Context.StrictFlat.World.eval_subst]),
    (``Context.StrictFlat.World.Bridge.weak, [``Context.StrictFlat.World.Bridge.enter, ``Context.StrictFlat.World.recBox_beta]),
    (``Context.StrictFlat.World.Bridge.path_beta, [``Context.StrictFlat.World.Bridge.agree, ``Context.StrictFlat.World.extract_include, ``Context.Locked.expose]),
    (``Context.StrictFlat.World.Bridge.live_joint, [``Context.StrictFlat.World.Bridge.termPath, ``Context.StrictFlat.World.eval_extract, ``Context.Russell.Elab.out, ``Context.StrictFlat.World.Bridge.weak]),
    (``Context.StrictFlat.World.Bridge.readAt_intro, [``Context.StrictFlat.World.Bridge.intro, ``Context.StrictFlat.World.extract_intro]),
    (``Context.StrictFlat.World.Closed.typed, [``RSTT.ModalSTT.Derives.mapBox, ``RSTT.ModalSTT.Derives.mappedVar]),
    (``Context.StrictFlat.World.Closed.computed, [``Context.StrictFlat.World.BoxMap.eval_map, ``Context.StrictFlat.World.run_introBox, ``Context.StrictFlat.World.run_recBox]),
    (``Context.StrictFlat.World.Closed.passes5, [``Context.StrictFlat.World.eval_extract, ``Context.StrictFlat.World.Closed.axiom5]),
    (``Context.StrictFlat.World.Closed.axiom6, [``Context.StrictFlat.World.Closed.computed, ``Context.StrictFlat.World.Closed.comparison, ``Context.StrictFlat.World.BoxMap.beta, ``Context.StrictFlat.World.name_fresh]),
    (``Context.StrictFlat.World.Closed.axiom7, [``Context.StrictFlat.World.Closed.computed, ``Context.StrictFlat.World.Closed.comparison, ``Context.StrictFlat.World.Closed.criterion]),
    (``Context.StrictFlat.World.Closed.inhabit, [``Context.StrictFlat.World.Closed.complete, ``Context.StrictFlat.World.Closed.extend, ``Context.StrictFlat.World.Closed.iterated_iff, ``Context.StrictFlat.World.Closed.computed]),
    (``Context.StrictFlat.World.Closed.covers_all, [``Context.StrictFlat.World.Closed.at_shape, ``Context.StrictFlat.World.Closed.all_degrees]),
    (``Context.StrictFlat.World.Closed.section_iff, [``Context.StrictFlat.World.Closed.lifts_of_value, ``Context.StrictFlat.World.Closed.test_of_lifts, ``Context.StrictFlat.World.Closed.inhabit]),
    (``Context.StrictFlat.World.Closed.raw_tests_iff, [``Context.StrictFlat.World.Closed.covers_all, ``Context.StrictFlat.World.Closed.computed]),
    (``Context.StrictFlat.Unary.valid, [``Context.StrictFlat.Unary.const_iso, ``Fibers.unique]),
    (``Context.StrictFlat.Unary.local_trivial, [``Context.StrictFlat.Unary.valid, ``Context.A2.Phoa.boundAt, ``Context.A2.Phoa.pair_mono]),
    (``Context.StrictFlat.Unary.predicate_small, [``Universe.small_isEquiv, ``Universe.small_pi]),
    (``Context.StrictFlat.Unary.decoded_trivial, [``Context.StrictFlat.Unary.predicate_trivial, ``Context.Family.comparison_projection]),
    (``Context.StrictFlat.Unary.uniform, [``Context.StrictFlat.Unary.decoded_trivial, ``Context.StrictFlat.World.Closed.inhabit, ``Context.StrictFlat.World.Closed.computed]),
    (``Context.StrictFlat.Unary.relative, [``Context.StrictFlat.Unary.tests, ``Context.StrictFlat.World.Closed.extend, ``Context.Family.beta]),
    (``Context.StrictFlat.Unary.condition_select, [``Context.StrictFlat.Unary.map_along, ``Context.StrictFlat.Unary.index_along, ``Context.A2.Phoa.both_pull]),
    (``Context.StrictFlat.Unary.model_select, [``Context.StrictFlat.Unary.code_along, ``Context.SimplicialUniverse.decode_pull]),
    (``Context.StrictFlat.Unary.quote_evidence, [``Context.Family.quoteTerm_pull, ``Context.Family.quote_unquote]),
    (``Context.StrictFlat.Unary.asMap_lambda, [``Context.StrictFlat.Unary.plug_map, ``Context.StrictFlat.Unary.eval_constant, ``Context.Presents.evaluate]),
    (``Context.StrictFlat.Unary.lambda_at, [``Context.StrictFlat.Unary.plug_at, ``Context.StrictFlat.Unary.eval_constant, ``Context.Presents.evaluate]),
    (``Context.StrictFlat.Unary.mapped, [``Context.StrictFlat.Unary.decoded, ``Fibers.detects, ``Context.StrictFlat.Unary.uniform]),
    (``Context.StrictFlat.Unary.specialize, [``Context.StrictFlat.Unary.target_input, ``Context.StrictFlat.Unary.constraint_input, ``Context.StrictFlat.Unary.mapped, ``Context.StrictFlat.Unary.computes, ``Context.StrictFlat.Unary.lambda_at]),
    (``Context.StrictFlat.World.Closed.assembleEquiv, [``Context.StrictFlat.World.Closed.lifting, ``Context.StrictFlat.World.Closed.unpack, ``TinyInterval.Derived.expN]),
    (``Context.StrictFlat.World.Closed.coordinates_iff, [``Context.StrictFlat.World.Closed.on_vertices, ``Context.StrictFlat.World.Closed.test_of_lifts, ``Context.StrictFlat.World.Closed.inhabit]),
    (``Context.StrictFlat.World.Closed.restrictLift_surjective, [``Context.StrictFlat.World.Closed.lift_all, ``Context.StrictFlat.World.Closed.beta, ``Context.StrictFlat.World.Closed.powers_fibration]),
    (``Context.StrictFlat.World.Closed.mere_of_local, [``Products.pulled_trivial, ``Contracts.extend_endpoint]),
    (``Context.StrictFlat.World.Closed.mere_of_equiv, [``Context.StrictFlat.World.Closed.mere_of_local, ``Fibers.unique, ``Fibers.detects]),
    (``Context.StrictFlat.Unary.witnessAt, [``Context.StrictFlat.Unary.presents, ``Context.StrictFlat.Unary.on_cube, ``Fibers.detects]),
    (``Context.StrictFlat.Unary.byDescent, [``Context.StrictFlat.World.Closed.mere_of_equiv, ``Context.StrictFlat.World.Closed.tests_from_boxes, ``Context.StrictFlat.World.Closed.lift_all, ``Context.StrictFlat.Unary.witnessAt, ``Context.StrictFlat.World.Closed.computed]),
    (``Context.A2.Clipped.rank_unique, [``Context.A2.Clipped.cut_rank, ``Context.A2.Clipped.drop_rank, ``Context.A2.Clipped.intervalPair]),
    (``Context.A2.Clipped.rank_exists, [``Context.A2.Clipped.admits, ``Context.A2.Clipped.cut_drop, ``Context.A2.Clipped.combine_split]),
    (``Context.A2.Clipped.rank_square, [``Context.A2.Clipped.nextReads, ``Context.A2.Clipped.rank_unique, ``Context.A2.Clipped.rank_exists]),
    (``Context.A2.Clipped.shape_elab, [``Context.A2.Clipped.previous, ``Context.A2.Clipped.current, ``Context.Russell.Elab.order, ``RSTT.FlatParameters.Probes.Clipped.sectionType]),
    (``Context.A2.Clipped.joint, [``Context.A2.Clipped.shape_elab, ``Context.A2.Clipped.decodedIso, ``Context.A2.Clipped.rank_square, ``Simplicial.iso_weak, ``Context.StrictFlat.World.Closed.computed])]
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
