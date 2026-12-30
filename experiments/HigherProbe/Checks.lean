import HigherProbe
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open HigherToposTheory
open CategoryTheory RSTT.HigherProbe RSTT.YonedaBridge in
example {B : SSet.{1}} [B.Quasicategory] {F : U.obj exampleShape ⟶ B}
    (h : SimplicialMap.IsFullyFaithful F) :
    HasLoop (rightMappingSpace (F.app _ left) (F.app _ right)) := detect h

#print axioms RSTT.HigherProbe.weak
#print axioms RSTT.HigherProbe.onPaths
#print axioms RSTT.HigherProbe.preserves
#print axioms RSTT.HigherProbe.preserves_loop
#print axioms RSTT.HigherProbe.localKan
#print axioms RSTT.HigherProbe.quasi
#print axioms RSTT.HigherProbe.identify
#print axioms RSTT.HigherProbe.comparison_weak
#print axioms RSTT.HigherProbe.paths
#print axioms RSTT.HigherProbe.pathsLarge
#print axioms RSTT.HigherProbe.imagePaths
#print axioms RSTT.HigherProbe.sendTo_weak
#print axioms RSTT.HigherProbe.noReverse
#print axioms RSTT.HigherProbe.noReverse_image
#print axioms RSTT.HigherProbe.Group.kan
#print axioms RSTT.HigherProbe.Group.atSource
#print axioms RSTT.HigherProbe.Group.connected
#print axioms RSTT.HigherProbe.Group.loops
#print axioms RSTT.HigherProbe.Group.imageLoops
#print axioms RSTT.HigherProbe.Group.imageLoops_map
#print axioms RSTT.HigherProbe.Group.preserved
#print axioms RSTT.HigherProbe.orderTwo
#print axioms RSTT.HigherProbe.source_loop
#print axioms RSTT.HigherProbe.orderTwo_image
#print axioms RSTT.HigherProbe.detect

open Lean in
run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if env.header.moduleNames[idx.toNat]! == `HigherProbe
      then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit."
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in HigherProbe."

/- Inspect the mathematical dependencies, following both types and bodies
through HCFP. An application to any given proof of full faithfulness must
be audited separately. -/
open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``RSTT.HigherProbe.detect,
      [``RSTT.HigherProbe.orderTwo_image, ``RSTT.HigherProbe.orderTwo,
       ``RSTT.HigherProbe.Group.preserved, ``RSTT.HigherProbe.Group.loops,
       ``RSTT.HigherProbe.preserves, ``RSTT.HigherProbe.onPaths, ``RSTT.HigherProbe.pathsLarge,
       ``RSTT.HigherProbe.comparison_weak, ``RSTT.HigherProbe.send_weak,
       ``RSTT.YonedaBridge.liftRight, ``homotopyCategoryULiftEquivalence,
       ``coherentNerveRightMappingIsoOfObjects,
       ``coherentRightMappingProjection_geometricWeakEquivalence,
       ``coherentRightMappingAdjunction_geometricWeakEquivalence_iff,
       ``SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap]),
    (``RSTT.HigherProbe.Group.imageLoops_map,
      [``RSTT.HigherProbe.Group.imageLoops, ``RSTT.HigherProbe.Group.atSource,
       ``RSTT.HigherProbe.onPaths, ``CategoryTheory.Functor.FullyFaithful.mulEquivEnd]),
    (``RSTT.HigherProbe.sendTo_weak,
      [``RSTT.HigherProbe.sendTo, ``RSTT.HigherProbe.comparison_weak, ``RSTT.HigherProbe.weak,
       ``RSTT.YonedaBridge.liftRight, ``simplicialGeometricWeakEquivalences_ulift_iff]),
    (``RSTT.HigherProbe.noReverse_image,
      [``RSTT.HigherProbe.noReverse, ``coherentNerveEdgeEquiv, ``edgeULiftDown])]
  let forbidden := [
    `HigherToposTheory.printedYonedaEmbedding_isFullyFaithful,
    `HigherToposTheory.printedYonedaRightMappingSpaceMap_geometric,
    `HigherToposTheory.printedYonedaRightMappingToSections_geometric,
    `HigherToposTheory.originalYoneda_fullyFaithful,
    `LeanFormalizations.Quasicategories.rlp_monomorphisms_representableLeftMapEvaluation,
    `RSTT.YonedaBridge.Printed.value_isIso,
    `RSTT.YonedaBridge.faithful, `RSTT.YonedaBridge.covariantFullyFaithful]
  for (n, expected) in tests do
    let mut seen : NameSet := {}
    let mut userNames : NameSet := {}
    let mut todo := [n]
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      let t := privateToUserName k
      userNames := userNames.insert t
      let idx := env.getModuleIdxFor? k
      let path := (idx.map (fun i => env.header.moduleNames[i.toNat]!)).getD Name.anonymous
      if [`Init,`Lean,`Std,`Mathlib,`Batteries].any (·.isPrefixOf path) then continue
      if let some ci := env.find? k then
        todo := ci.type.getUsedConstants.toList ++ todo
        if let some v := ci.value? (allowOpaque := true) then
          todo := v.getUsedConstants.toList ++ todo
    for d in expected do
      unless userNames.contains d do throwError "Missing {d} in {n}"
    for d in forbidden do
      if userNames.contains d then throwError "Unexpected dependency of {n} on {d}"
    logInfo m!"Checked {expected.length} dependencies and {forbidden.length} exclusions for {n}."
