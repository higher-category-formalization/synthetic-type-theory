import CoherentYoneda
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Simplicial RSTT.Simplicial.Split RSTT.Simplicial.Split.External
open RSTT.YonedaBridge HigherToposTheory
#print axioms Diagram.compare
#print axioms natural
#print axioms faithful
#print axioms onHom
#print axioms covariantFullyFaithful
#print axioms Pair.existsComparison
#print axioms Pair.independent
#print axioms Pair.verticalEquivalence
#print axioms Interval.triangle
#print axioms Pair.transfer
#print axioms Pair.direct
#print axioms Pair.compatible
#print axioms Pair.allTests
#print axioms Spaces.representable

open Lean in
run_meta do
  let env ← getEnv
  let roots := [`CoherentYoneda]
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if roots.any (·.isPrefixOf env.header.moduleNames[idx.toNat]!)
      then acc.push n else acc) (#[] : Array Name)
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations across the transfer packages."

/- Follow values including opaque proofs. Stop at external library declarations. -/
open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``Diagram.compare, [``Diagram.reedy, ``Diagram.small, ``Diagram.name, ``Diagram.fiberIso, ``Diagram.square, ``SpaceBridge.classifyUnique, ``SpaceBridge.genericFamilyAt, ``SpaceBridge.genericFamilyComparison, ``SpaceBridge.classify]),
    (``natural, [``curryHom, ``agreement, ``Diagram.compare, ``printedYonedaMap_eq_mappingSpaceDiagram]),
    (``covariantFullyFaithful, [``natural, ``faithful, ``changeFF, ``printedYonedaEmbedding_isFullyFaithful, ``Diagram.compare]),
    (``onHom, [``faithful, ``natural]),
    (``Pair.allTests, [``Pair.represents, ``Fixed.realizes, ``Fixed.represents, ``Fixed.named, ``Fixed.universal, ``printedYonedaStrictTargetFiberComparison_geometric, ``Slice.css, ``Slice.twice, ``Diagram.fiberIso, ``SpaceBridge.genericFamilyAt]),
    (``Pair.existsComparison, [``Pair.extend, ``Pair.groupoid, ``SpaceBridge.rowExtend, ``SpaceBridge.counitLift]),
    (``Pair.verticalEquivalence, [``Pair.independent, ``Pair.Family.parametric, ``Pair.Family.horizontal_eval, ``Pair.Family.vertical_eval, ``Representable.trivial, ``Native.yonedaWeak]),
    (``Pair.change, [``Interval.triangle, ``Interval.common, ``Interval.leg, ``Interval.evalEquivalence, ``Interval.comp, ``natural]),
    (``Pair.compatible, [``Pair.viaFamily_input_assoc, ``Pair.viaFamily_square, ``Pair.viaFamily, ``Pair.verticalEquivalence, ``Pair.transfer, ``Pair.change, ``Interval.triangle, ``Pair.embedding, ``Representable.trivial, ``Native.yonedaWeak]),
    (``Pair.direct, [``Pair.strictEmbedding, ``Strict.square, ``Pair.change, ``printedYonedaStrictSectionEvaluation_comparison, ``Native.yonedaWeak]),
    (``Spaces.representable, [``Pair.represents, ``Fixed.realizes, ``SpaceBridge.name])]
  for (n, expected) in tests do
    let mut seen : NameSet := {}
    let mut todo := [n]
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      unless (`RSTT).isPrefixOf k do continue
      if let some ci := env.find? k then
        if let some v := ci.value? (allowOpaque := true) then
          todo := v.getUsedConstants.toList ++ todo
    for d in expected do
      unless seen.contains d do throwError "Proof of {n} no longer uses {d}"
    logInfo m!"Checked {expected.length} dependencies of {n}."

/- Check the direction of the constructions as well as their conclusions. -/
open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``homDiagram, [``printedYonedaMap, ``printedYonedaEmbedding, ``printedYonedaEmbedding_isFullyFaithful]),
    (``embedding, [``printedYonedaMap, ``printedYonedaEmbedding, ``Pair.embedding, ``Pair.output]),
    (``Pair.existsComparison, [``Pair.sectionComparison, ``Pair.rowEval, ``Representable.evaluation,
      ``Pair.transferred, ``Pair.embedding]),
    (``Pair.Family.horizontal, [``Pair.rowEval, ``Representable.evaluation]),
    (``Pair.Family.vertical, [``Pair.rowEval, ``Representable.evaluation]),
    (``Interval.triangle, [``faithful, ``onHom, ``printedYonedaEmbedding_isFullyFaithful])]
  for (n, excluded) in tests do
    let mut seen : NameSet := {}
    let mut todo := [n]
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      if excluded.contains k then throwError "{n} depends on {k}"
      unless (`RSTT).isPrefixOf k do continue
      if let some ci := env.find? k then
        if let some v := ci.value? (allowOpaque := true) then
          todo := v.getUsedConstants.toList ++ todo
    logInfo m!"Checked {excluded.length} exclusions for {n}."
