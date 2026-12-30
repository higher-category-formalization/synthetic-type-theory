import ClassifyingDiagram
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.ClassifyingDiagram RSTT.Simplicial.Transfer.FinStar
open LeanFormalizations.CompleteSegalSpaces

#print axioms complete
#print axioms cells
#print axioms cells_h
#print axioms cells_v
#print axioms leftFibration
#print axioms lifts
#print axioms fiber
#print axioms project_grid
#print axioms over_natural
#print axioms Names.comparison
#print axioms Names.over_base
#print axioms Names.left
#print axioms Cut.natural
#print axioms Pointed.finStar_complete
#print axioms Pointed.forgetMark_left
#print axioms Pointed.marked
#print axioms Pointed.fiberElements
#print axioms Pointed.load_change
#print axioms Pointed.endpoint
#print axioms Pointed.endpoint_composite
#print axioms Pointed.permutation_projections
#print axioms Pointed.modal_fold
#print axioms Pointed.nondegenerate
#print axioms Pointed.loop_moves
#print axioms Pointed.equivalence
#print axioms Pointed.respects
#print axioms Pointed.all_complete
#print axioms Pointed.all_left

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`ClassifyingDiagram).isPrefixOf env.header.moduleNames[idx.toNat]! then acc.push n else acc)
    (#[] : Array Name)
  for n in [``complete, ``Names.left, ``Pointed.all_left] do
    unless names.contains n do throwError "Missing {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations of ClassifyingDiagram."

/- Follow bodies including the local auxiliary proofs produced by Lean.
A mention only in the type of a theorem does not pass this test. -/
open Lean in
run_cmd do
  let env ← getEnv
  let tests := [
    (``complete, [``coherentNerve_completeSegal_conditions_of_quasicategory]),
    (``cells, [``coherentNerveSimplexEquiv, ``nerveEquivalence, ``unweight]),
    (``leftFibration, [``isReedyLeftFibration_covariantRepresentableProjection, ``complete]),
    (``cones, [``covariantRepresentableObjEquiv, ``grids]),
    (``lifts, [``cones, ``Apex.decompose]),
    (``project_grid, [``covariantRepresentableProjection_objEquiv, ``zeroFace]),
    (``over_natural, [``cones_h, ``cones_v, ``Apex.cone_pull]),
    (``Names.decorate_pull, [``ModalFin.Family.Points.fromStart_pull, ``Names.natural]),
    (``Names.compare_change, [``over_natural, ``Names.decorate_pull]),
    (``Names.comparison, [``Names.level, ``Names.compare_change]),
    (``Names.over_base, [``Names.compare_drop]),
    (``Names.left, [``left_of_iso, ``Names.arrow, ``leftFibration]),
    (``Pointed.forgetMark_left, [``Names.left, ``Pointed.names]),
    (``Pointed.load_change, [``over_natural, ``Based.natural]),
    (``Pointed.endpoint, [``Pointed.load_change, ``move_eq]),
    (``Pointed.loop_action, [``Pointed.load_change, ``Bridge.loop_transport]),
    (``Pointed.covers, [``Bridge.essentiallySurjective]),
    (``Pointed.all_left, [``Names.left, ``Pointed.allNames])]
  for (n, required) in tests do
    let mut deps : NameSet := {}
    let mut work := [n]
    while let k :: rest := work do
      work := rest
      let some ci := env.checked.get.find? k | throwError "Missing declaration {k}"
      let some body := ci.value? (allowOpaque := true) | throwError "No body for {k}"
      for d in body.getUsedConstants do
        if deps.contains d then continue
        deps := deps.insert d
        if n.isPrefixOf d && n != d then work := d :: work
    for d in required do
      unless deps.contains d do throwError "Body of {n} does not use {d}"
  logInfo m!"Verified direct dependencies of {tests.length} proof and program bodies."
