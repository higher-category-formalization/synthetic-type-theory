import OperadGeometry
import Lean.Util.CollectAxioms
import Lean.Elab.Command

-- The examples in the README.
section
open CategoryTheory HigherToposTheory RSTT.OperadGeometry

universe u
example {C : Type u} [SmallCategory C] (F : C ⥤ Cat.{u,u}) :
    (comparison F).hom ≫ relativeNerveProjection (F ⋙ nerveFunctor) =
      nerveMap (Grothendieck.forget F) :=
  comparison_over F
end

section
open RSTT.OperadGeometry RSTT.FinLifts RSTT.Simplicial.Transfer.FinStar

example {q : Prop} {A B : Type} [AddCommGroup A] [AddCommGroup B] [Nontrivial B]
    (X Y : ListObj q A) (f : Based X.arity Y.arity)
    (u : Projections.Ops X Y f) (j : Fin Y.arity) :
    RSTT.ClassifyingDiagram.Higher.hasLoop (Higher.Strict.fiber B X Y f) :=
  Higher.Strict.loop B X Y f u j
end

open RSTT.OperadGeometry

#print axioms Prefix.compatible
#print axioms encode_restrict
#print axioms encode_decode
#print axioms decode_encode
#print axioms comparison
#print axioms comparison_over
#print axioms inverse_over
#print axioms OverIso.marked
#print axioms cocartesian
#print axioms edge_test
#print axioms classified
#print axioms Operators.operators
#print axioms Operators.target
#print axioms Operators.markedOver
#print axioms Operators.canonical
#print axioms Operators.inert_iff
#print axioms comparison_reindex
#print axioms grothendieck_reindex
#print axioms Restricted.operators
#print axioms Restricted.over
#print axioms Restricted.pullback
#print axioms Restricted.contrast
#print axioms Higher.kan
#print axioms Higher.inner
#print axioms Higher.pullback
#print axioms Higher.cartesian
#print axioms Higher.baseIso
#print axioms Higher.over
#print axioms Higher.inner_p
#print axioms Higher.quasi_total
#print axioms Higher.lifts
#print axioms Higher.everywhere
#print axioms Higher.criterion
#print axioms Higher.edges
#print axioms Higher.marked
#print axioms Higher.marking
#print axioms Higher.assemble
#print axioms Higher.not_left
#print axioms Higher.restricted
#print axioms Higher.operations_kan
#print axioms Higher.operations_loop
#print axioms Higher.fiber
#print axioms Higher.leg_cocartesian
#print axioms Higher.post
#print axioms Higher.decomposition
#print axioms Higher.decomposition_π
#print axioms Higher.Binary.loop
#print axioms Higher.Binary.add
#print axioms Higher.Binary.moved
#print axioms Higher.include_over
#print axioms Higher.include_edge
#print axioms Higher.include_vertex
#print axioms Higher.preserves_marking
#print axioms Higher.isofibration
#print axioms Higher.reedy
#print axioms Higher.complete
#print axioms Higher.row_zero_criterion
#print axioms Higher.Strict.General.natural
#print axioms Higher.Strict.General.strictPullback
#print axioms Higher.Strict.General.read_point
#print axioms Higher.Strict.vertex_read
#print axioms Higher.Strict.identify
#print axioms Higher.Strict.triangle
#print axioms Higher.Strict.send_weak
#print axioms Higher.Strict.projection_fibration
#print axioms Higher.Strict.homotopy
#print axioms Higher.Strict.kan
#print axioms Higher.Strict.weak
#print axioms Higher.Strict.loop
#print axioms Higher.Strict.include_read
#print axioms Higher.Strict.include_project
#print axioms Higher.Strict.post
#print axioms Higher.Strict.decomposition
#print axioms Higher.Strict.decomposition_π

open Lean in
run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`OperadGeometry).isPrefixOf env.header.moduleNames[idx.toNat]!
      then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations found in OperadGeometry"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in OperadGeometry."

open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``comparison, [``encode, ``decode, ``encode_restrict, ``Prefix.post_comp, ``Prefix.post_more,
      ``Prefix.compatible, ``Read.compatible, ``Read.middle, ``Read.step_comp, ``encode_decode, ``decode_encode]),
    (``classified, [``comparison, ``OverIso.classified, ``OverIso.marked,
      ``HigherToposTheory.RelativeNerve.relativeNerve_quasicategoryDiagram,
      ``HigherToposTheory.MarkedSSet.isCartesianEquivalence_of_isIso]),
    (``Operators.markedOver, [``comparison, ``Operators.totalIso, ``Operators.marking,
      ``RSTT.FinLifts.Palette.compare, ``RSTT.FinLifts.Palette.comparisonFull, ``OverIso.cocartesian]),
    (``Restricted.pullback, [``grothendieck_reindex, ``comparison_reindex,
      ``HigherToposTheory.isPullback_relativeNerveReindex, ``Restricted.full,
      ``Operators.totalIso]),
    (``Restricted.contrast, [``Restricted.cocartesian, ``Restricted.operators, ``RSTT.FinLifts.restricted]),
    (``Operators.target, [``Operators.cocartesian, ``RSTT.FinLifts.cocart,
      ``HigherToposTheory.RelativeNerve.relativeNerve_quasicategoryDiagram]),
    (``Higher.everywhere, [``Higher.lifts, ``Higher.over, ``Higher.discrete_edge, ``Higher.objects,
      ``Higher.cocartesian, ``Higher.cartesian, ``Higher.pullback, ``Higher.localFib, ``Higher.to_discrete,
      ``Higher.factor, ``Higher.unique, ``RSTT.FinLifts.universal, ``Higher.pair_assoc,
      ``HigherToposTheory.isPCartesianEdge_coherentNerveEdgeOfPoint_iff,
      ``HigherToposTheory.simplicialNerveMap_innerFibration_between_quasicategories,
      ``HigherToposTheory.isHomotopyCartesian_of_isPullback]),
    (``Higher.marking, [``Higher.criterion, ``Higher.cartesian, ``Higher.necessary,
      ``Higher.over_discrete, ``Higher.rigid, ``HigherToposTheory.isHomotopyCartesian_iff_of_fibration]),
    (``Higher.restricted, [``Higher.edges, ``Higher.over, ``RSTT.FinLifts.fold_not_inert]),
    (``Higher.operations_loop, [``Higher.Track.loop, ``RSTT.ClassifyingDiagram.Higher.detects]),
    (``Higher.decomposition, [``Higher.assembleChain, ``Higher.degree, ``Higher.project,
      ``RSTT.FinLifts.Projections.operations, ``RSTT.FinLifts.Mapping.asProduct]),
    (``Higher.Binary.add, [``Higher.Binary.action, ``RSTT.ClassifyingDiagram.FinGeometry.fold_action]),
    (``Higher.Binary.moved, [``RSTT.ClassifyingDiagram.FinGeometry.moved]),
    (``Higher.reedy, [``Higher.isofibration, ``Higher.include_vertex, ``Higher.include_edge, ``Higher.include_over,
      ``RSTT.FinLifts.Classifying.isofibration,
      ``LeanFormalizations.CompleteSegalSpaces.coherentNerve_isReedyFibration_of_quasicategoryIsofibrations]),
    (``Higher.row_zero_criterion, [``Higher.row_zero, ``Higher.criterion]),

    (``Higher.Strict.vertex_read, [``Higher.Strict.General.baseVertex_read,
      ``Higher.Strict.General.read_point, ``Higher.discrete_edge,
      ``HigherToposTheory.coherentNerveEdgeEquiv_apply, ``HigherToposTheory.rightMappingSpaceMap_homEquiv,
      ``HigherToposTheory.rightMappingSpaceHomEquiv_const_edgeVertex]),
    (``Higher.Strict.weak, [``Higher.Strict.send_weak, ``Higher.Strict.identify,
      ``Higher.Strict.General.strictPullback, ``Higher.Strict.General.natural, ``Higher.fiber,
      ``HigherToposTheory.coherentRightMappingProjection_geometricWeakEquivalence,
      ``HigherToposTheory.coherentRightMappingCounit_geometricWeakEquivalence,
      ``HigherToposTheory.coherentNerveRightMappingIso_naturality]),
    (``Higher.Strict.homotopy, [``Higher.Strict.projection_fibration, ``Higher.inner,
      ``HigherToposTheory.fibration_rightMappingSpaceMap, ``HigherToposTheory.isHomotopyCartesian_of_isPullback]),
    (``Higher.Strict.loop, [``Higher.Strict.kan, ``Higher.Strict.weak, ``Higher.operations_loop]),
    (``Higher.Strict.decomposition_π, [``Higher.Strict.decomposition, ``Higher.decomposition_π,
      ``Higher.Strict.identify, ``Higher.decomposition]),
    (``Higher.Strict.post, [``Higher.post, ``Higher.Strict.triangle]),
    (``Higher.Strict.include_read, [``Higher.Strict.General.read_point, ``Higher.Strict.include_forget,
      ``Higher.Strict.send_natural, ``Higher.Strict.triangle]),
    (``Higher.Strict.include_project, [``Higher.Strict.send_natural, ``Higher.Strict.project]),
    (``Higher.post, [``Higher.project, ``Higher.incl, ``RSTT.ClassifyingDiagram.FinGeometry.projection_action])]
  for (n, expected) in tests do
    let mut seen : NameSet := {}
    let mut todo := [n]
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      unless (`RSTT.OperadGeometry).isPrefixOf ((privateToUserName? k).getD k) do continue
      let some ci := env.find? k | continue
      let some v := ci.value? (allowOpaque := true) | continue
      todo := v.getUsedConstants.toList ++ todo
    for d in expected do
      unless seen.contains d do throwError "Proof of {n} no longer uses {d}"
    logInfo m!"Checked {expected.length} dependencies of {n}."
