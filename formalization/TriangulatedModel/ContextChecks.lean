import TriangulatedModel.CodeTerms
import TriangulatedModel.SortComparison
import TriangulatedModel.BoundaryComparison
import TriangulatedModel.RestrictionTerm
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Triangulated RSTT.Triangulated.Context
#print axioms ModeAction.transpose_comp
#print axioms ModeAction.key_horiz
#print axioms ModeAction.lock_assoc
#print axioms Locked.access_pair
#print axioms Locked.access_subst
#print axioms Locked.cartesian
#print axioms Locked.eta
#print axioms Locked.pi_subst
#print axioms Locked.pi_eta
#print axioms Locked.lam_subst
#print axioms Locked.app_beta
#print axioms Locked.app_subst
#print axioms Locked.boxAt_subst
#print axioms Locked.introAt_subst
#print axioms Locked.branch_pair
#print axioms Locked.letMod_beta
#print axioms Locked.letMod_subst
#print axioms Scope.Renames.up
#print axioms Scope.key_renames
#print axioms Scope.Elab.forget
#print axioms Scope.Elab.action
#print axioms Scope.Elab.pair_zero
#print axioms Scope.Elab.lift
#print axioms Scope.Elab.single
#print axioms Scope.Elab.branch
#print axioms Scope.Elab.beta
#print axioms Scope.Elab.eta
#print axioms Scope.Elab.letBeta
#print axioms Family.ind_pull
#print axioms Family.ind_beta
#print axioms Family.basedLift_top
#print axioms Scope.Elab.paths
#print axioms Scope.Elab.double
#print axioms Scope.Elab.fstBeta
#print axioms Scope.Elab.sndBeta
#print axioms Scope.Elab.pairEta
#print axioms Scope.Elab.indBeta
#print axioms Family.split_beta
#print axioms Family.split_eta
#print axioms Family.splitAt_pull
#print axioms Family.curriedSplit_beta
#print axioms Family.indTerm_beta
#print axioms Scope.Frame.entry_pair
#print axioms Russell.Elab.forget
#print axioms Russell.Elab.pointed
#print axioms Russell.Elab.induction
#print axioms Russell.Elab.classify
#print axioms IsoFibers.pointTo_beta
#print axioms IsoFibers.split_tuple
#print axioms IsoFibers.atTarget_beta
#print axioms IsoFibers.proof_beta
#print axioms Ua.identity_map
#print axioms Ua.compute_map
#print axioms Ua.action_weak
#print axioms Ua.ua_trivial
#print axioms Ua.pull_ua
#print axioms Ua.pull_idToEquiv
#print axioms Russell.Elab.univalence
#print axioms Russell.Elab.pathBeta
#print axioms Russell.Elab.openUa
#print axioms SetPaths.mono
#print axioms SetPaths.src_refl
#print axioms A2.order
#print axioms A2.unique
#print axioms A2.apart
#print axioms A2.emptyElim
#print axioms A2.meaning
#print axioms A2.meet_read
#print axioms A2.join_read
#print axioms Russell.Elab.binary
#print axioms Russell.Elab.simplex
#print axioms A2.ordered
#print axioms A2.interpreted_sort
#print axioms A2.sort_retract
#print axioms A2.compute
#print axioms A2.Raw.comparison
#print axioms A2.reads_unique
#print axioms A2.comparison
#print axioms A2.simplex_square
#print axioms A2.simplexIso
#print axioms A2.side_rank
#print axioms A2.other_rank
#print axioms A2.diag_rank
#print axioms A2.RawBoundary.faces
#print axioms Family.ap_refl
#print axioms Boundary.unpack
#print axioms A2.Restriction.side_computation
#print axioms A2.Restriction.diag_computation
#print axioms A2.Restriction.common_computation
#print axioms A2.Restriction.triangle_pull
#print axioms A2.Restriction.path_change
#print axioms Boundary.pack_pull
#print axioms A2.Restriction.toBoundary_subst
#print axioms A2.Restriction.beta
#print axioms A2.Restriction.restriction_pull
#print axioms model
#print axioms telescope_square
#print axioms Family.pi_pull
#print axioms Family.sigma_pull
#print axioms Family.identity_pull
#print axioms Family.app_beta
#print axioms Family.app_pull
#print axioms Family.lam_pull
#print axioms Family.eta
#print axioms Family.sum_eta
#print axioms Family.pack_pull
#print axioms Family.induction_pull
#print axioms Family.induction_beta
#print axioms Family.comparison_natural
#print axioms Code.pi_pull
#print axioms Code.sigma_pull
#print axioms Code.identity_pull

open Lean in
run_meta do
  let env ← getEnv
  let localDecl := fun n => match env.getModuleIdxFor? n with
    | none => false
    | some i => (`TriangulatedModel).isPrefixOf env.header.moduleNames[i.toNat]! ||
        env.header.moduleNames[i.toNat]! == `Foundation.Semantics.Comprehension ||
        (`LICSModes).isPrefixOf env.header.moduleNames[i.toNat]! ||
        (`FlatParameters).isPrefixOf env.header.moduleNames[i.toNat]! ||
        (`TriangulatedSyntax).isPrefixOf env.header.moduleNames[i.toNat]!
  let names := env.constants.fold (fun acc n _ =>
    if localDecl n then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in the split model and its local dependencies."
  let tests : List (Name × List Name) := [
    (``ModeAction.key_horiz, [``ModeAction.lock_thin, ``ModeAction.thin, ``ModeAction.key]),
    (``ModeAction.lock_assoc, [``ModeAction.compLock, ``ModeAction.compose, ``ModeAction.thin]),
    (``Locked.access_pair, [``Locked.pair_newest, ``Locked.pair_coord, ``ModeAction.key]),
    (``Locked.access_subst, [``Locked.lift_newest, ``Locked.lift_coord, ``ModeAction.key]),
    (``Locked.pi_subst, [``Locked.encode_subst, ``RowProducts.fibration, ``RowProducts.preserves]),
    (``Locked.app_subst, [``Locked.pi_eta, ``Locked.lam_subst, ``Locked.graph_lift]),
    (``Locked.branch_pair, [``ModeAction.transpose_comp, ``Locked.branchArgument, ``Locked.introAt]),
    (``Locked.letMod_beta, [``Locked.eliminate_beta, ``Locked.branch_graph, ``RowProducts.solve_top,
      ``Locked.step_trivial, ``Modal.stable_step]),
    (``Locked.letMod_subst, [``Locked.eliminate_subst, ``Locked.branch_subst,
      ``RowProducts.solve_subst, ``RowProducts.classify_subst]),
    (``Scope.key_renames, [``ModeAction.key_horiz, ``Scope.post_left, ``RSTT.LICS.RenOK.key]),
    (``Scope.Renames.up, [``Locked.access_subst, ``RSTT.LICS.RenOK.up]),
    (``Scope.Elab.action, [``Scope.entry_locked, ``ModeAction.lock_plain_right]),
    (``Scope.Elab.pair_zero, [``Scope.Elab.action, ``Locked.access_pair]),
    (``Scope.Elab.lift, [``Scope.Elab.last, ``Locked.lift_newest, ``Locked.pair_newest]),
    (``Scope.Elab.branch, [``Locked.branch_pair, ``Scope.Elab.branchArgument]),
    (``Scope.Elab.beta, [``Locked.app_beta, ``Scope.Elab.forget, ``Scope.Elab.single]),
    (``Scope.Elab.eta, [``Scope.Elab.openPi, ``Locked.body_subst, ``Locked.pi_eta]),
    (``Scope.Elab.letBeta, [``Locked.letMod_beta, ``Scope.Elab.joint, ``RSTT.LICS.motive_beta]),
    (``Family.ind_pull, [``Family.basedJ_pull, ``Family.double_lift, ``Family.eliminate_pull]),
    (``Family.basedLift_top, [``Family.basedLift_proj, ``Family.basedLift_square]),
    (``Scope.Elab.indBeta, [``Family.basedJ_beta, ``Family.constantPath, ``Family.eliminate_beta]),
    (``Scope.Elab.double, [``Scope.Elab.plainSingle, ``Family.proofValue]),
    (``Scope.Elab.sndBeta, [``Family.first_beta, ``Family.second_beta, ``Scope.Elab.fstBeta]),
    (``Scope.Elab.pairEta, [``Family.sum_eta]),
    (``Family.splitAt_pull, [``Family.split_pull, ``Family.unpackMap_lift, ``Family.packMap_lift]),
    (``Family.curriedSplit_beta, [``Family.splitAt_beta, ``Family.pair_packMap, ``Family.pack_unpack]),
    (``Family.indTerm_beta, [``Family.atBranch, ``Family.basedJ_beta, ``Family.beta]),
    (``Scope.Frame.entry_pair, [``Locked.access_pair, ``RSTT.FlatParameters.Env.entry_zero]),
    (``Russell.Elab.pointed, [``Russell.Elab.variableType, ``Scope.plain_lock]),
    (``Russell.Elab.induction, [``Russell.Elab.weakened, ``Russell.Elab.point, ``Family.indTerm]),
    (``Russell.Elab.classify, [``Family.classified, ``Universe.classify]),
    (``IsoFibers.pointTo_beta, [``Family.basedJ_beta, ``IsoFibers.tuple_refl]),
    (``IsoFibers.proof_beta, [``Products.beta, ``IsoFibers.split_tuple, ``IsoFibers.pointTo]),
    (``Ua.identity_map, [``Ua.idAction, ``IsoFibers.proof_over, ``Universe.Maps.Data.beta]),
    (``Ua.compute_map, [``Ua.apply, ``Ua.identity_map, ``Ua.openMap_beta]),
    (``Ua.action_weak, [``Universe.Split.weak_after_base_change, ``Ua.body, ``Ua.weak]),
    (``Ua.ua_trivial, [``Fibers.unique, ``Universe.Equivalences.target_trivial, ``Ua.beta]),
    (``Ua.pull_idToEquiv, [``Family.operation_pull, ``Family.lam_pull, ``Family.identity_pull]),
    (``Russell.Elab.univalence, [``Ua.action_weak, ``Ua.ua_trivial, ``Ua.ua, ``Ua.univalent]),
    (``Russell.Elab.pathBeta, [``Russell.Elab.pathApply, ``RSTT.FlatParameters.Canonical.beta, ``Ua.compute]),
    (``Russell.Elab.openUa, [``Russell.Elab.earlier, ``Russell.Elab.variableCode, ``Russell.Elab.univalence]),
    (``SetPaths.mono, [``Identity.curve_mono, ``SetPaths.atZero, ``components_invert]),
    (``A2.order, [``A2.equal, ``SetPaths.src_refl, ``A2.proof]),
    (``A2.apart, [``Interval.distinct, ``A2.bottom_ne_top, ``A2.equal]),
    (``A2.meaning, [``A2.meetDistrib, ``A2.irrel, ``A2.impossible, ``A2.emptyElim, ``A2.apart]),
    (``A2.meet_read, [``A2.meet_beta, ``A2.beta, ``Family.beta]),
    (``Russell.Elab.binary, [``A2.applied, ``Family.body_change, ``Russell.Elab.same]),
    (``Russell.Elab.simplex, [``Russell.Elab.order, ``Russell.Elab.axisLeft, ``Russell.Elab.axisRight,
      ``Russell.Elab.meet, ``A2.bounded]),
    (``A2.ordered, [``A2.order, ``A2.factors, ``A2.le_pull, ``Family.splitIso]),
    (``A2.sort_retract, [``A2.ordered_meet, ``A2.meetJoin, ``A2.joinAbsorb, ``A2.forget_mono]),
    (``A2.compute, [``A2.sort_retract, ``A2.interpreted_sort, ``A2.ordering_beta]),
    (``A2.Raw.comparison, [``A2.Raw.pack, ``RSTT.FlatParameters.Triangle.orderingBeta,
      ``RSTT.TT.Expr.sub_wk]),
    (``A2.reads_unique, [``A2.Raw.comparison, ``A2.higher, ``A2.lower, ``Russell.Elab.binary,
      ``RSTT.FlatParameters.Triangle.orderingTyped]),
    (``A2.comparison, [``A2.returns, ``A2.retraction_beta, ``A2.compute,
      ``RSTT.FlatParameters.Triangle.retractionTyped, ``Russell.Elab.simplex]),
    (``A2.simplexIso, [``A2.trianglePair_simplex, ``A2.cuts_ext, ``A2.ordered_cuts, ``A2.interpreted_sort]),
    (``A2.other_rank, [``A2.tuple_rank, ``A2.leTop, ``A2.face12]),
    (``A2.Restriction.side_computation, [``A2.side_rank, ``A2.RawBoundary.projections,
      ``Boundary.unpack, ``Family.beta]),
    (``A2.Restriction.diag_computation, [``A2.diag_rank, ``A2.RawBoundary.projections,
      ``Boundary.coords_second, ``Family.beta]),
    (``A2.Restriction.common_computation, [``A2.RawBoundary.typed, ``A2.RawBoundary.projections,
      ``A2.Restriction.common_eq, ``A2.Restriction.start_left, ``A2.Restriction.start_right,
      ``A2.Restriction.proof_eq, ``A2.Restriction.ap_equal, ``Boundary.triple_path, ``Family.ap_refl,
      ``Family.basedJ_beta, ``Family.evaluateAt_graph]),
    (``A2.Restriction.triangle_pull, [``A2.Restriction.triple_anchor, ``A2.Restriction.condition_pull,
      ``Family.pi_pull]),
    (``A2.Restriction.path_change, [``A2.Restriction.path_refl, ``A2.Restriction.triple_side,
      ``A2.Restriction.read_change, ``Family.body_change]),
    (``Boundary.pack_pull, [``Boundary.encode_pull, ``Boundary.triple_pull,
      ``Boundary.twice_right, ``Family.packMap_lift, ``Family.identity_pull]),
    (``A2.Restriction.toBoundary_subst, [``Boundary.pack_pull, ``Binder.Along.evaluate,
      ``A2.Restriction.path_change, ``A2.Restriction.triple_diag, ``Family.lam_pull]),
    (``A2.Restriction.beta, [``Family.app_beta, ``A2.Restriction.toBoundary_subst,
      ``A2.Restriction.specialize]),
    (``A2.Restriction.restriction_pull, [``Family.lam_pull, ``A2.Restriction.expression_pull,
      ``A2.Restriction.toBoundary_subst, ``Boundary.pairs_pull]),
    (``telescope_square, [``RSTT.Semantics.CwF.Tel.cartesian, ``cartesian]),
    (``Family.graph_lift, [``RSTT.Semantics.CwF.lift_graph, ``Family.graph_eq]),
    (``Family.pi_pull, [``Family.encode_pull, ``Products.universal]),
    (``Family.sigma_pull, [``Family.encode_pull, ``Products.universal]),
    (``Family.lam_pull, [``Family.body_change, ``Family.input_pull, ``Family.transpose]),
    (``Family.app_beta, [``Family.beta, ``Products.ev_reindex]),
    (``Family.pack_pull, [``Family.input_pull, ``Family.graph_lift]),
    (``Family.sum_eta, [``Family.first_input, ``Family.pack_result]),
    (``Family.induction_beta, [``Family.pathIso, ``Family.eliminate_beta,
      ``Rule.enter_trivial, ``Identity.refl_trivial]),
    (``Family.induction_pull, [``Family.J_pull, ``Family.eliminate_pull,
      ``Family.branchName_pull, ``Family.instance_pull]),
    (``Family.comparison_natural, [``Universe.classify, ``Family.classify_pull]),
    (``Code.pi_pull, [``Universe.small_pi, ``Family.encode_pull]),
    (``Code.sigma_pull, [``Universe.small_comp, ``Family.encode_pull]),
    (``Code.identity_pull, [``Universe.small_eval, ``Family.identity_pull])]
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
