import GrothSyntax
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Simplicial.Split.Groth

#print axioms chosen
#print axioms points
#print axioms SumIso.over
#print axioms SumIso.evaluates
#print axioms Morphism.computes
#print axioms Morphism.composition
#print axioms Morphism.arrowPull
#print axioms RSTT.Simplicial.Split.Groth.transport
#print axioms Bridge.realizes
#print axioms Bridge.Reading.vertical
#print axioms Bridge.comparison
#print axioms Row.functionEquiv
#print axioms Row.rowComp
#print axioms Row.represented

open Lean in
run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.Split.Groth).isPrefixOf (privateToUserName n)
    then acc.push n else acc) (#[] : Array Name)
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in GrothSyntax."

/- Follow types and bodies, including opaque proofs and the private
helpers of the dependencies. Stop at general infrastructure. -/
open Lean in
run_meta do
  let env ← getEnv

  let tests := [
    (``Bridge.realizes, [``Bridge.existsReading, ``RSTT.Simplicial.Split.Groth.transport,
      ``lifted, ``RSTT.Simplicial.Split.External.Sections.liftLine,
      ``RSTT.Simplicial.Segal.Covariant.act,
      ``RSTT.Simplicial.Split.Open.sound,
      ``RSTT.Simplicial.DirectedUniverse.generic_left]),
    (``Bridge.Reading.vertical,[``RSTT.Simplicial.DirectedUniverse.Action.any_lift]),
    (``Bridge.comparison,[``RSTT.Simplicial.SpaceBridge.inducedEvaluation,
      ``HigherToposTheory.pointedMappingYonedaAdjoint_homotopic_transport]),
    (``Row.represented, [``Row.recovers, ``RSTT.Simplicial.SpaceBridge.liftBetween]),
    (``Morphism.computes,[``Morphism.applied,``Morphism.read,``RSTT.Simplicial.Split.Open.sound])]
  let forbidden := [
    `HigherToposTheory.printedYonedaEmbedding_isFullyFaithful,
    `HigherToposTheory.printedYonedaRightMappingSpaceMap_geometric,
    `HigherToposTheory.printedYonedaRightMappingToSections_geometric,
    `HigherToposTheory.originalYoneda_fullyFaithful,
    `RSTT.YonedaBridge.Printed.value_isIso,
    `RSTT.YonedaBridge.covariantFullyFaithful]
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
