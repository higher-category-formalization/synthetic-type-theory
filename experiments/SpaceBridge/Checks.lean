import SpaceBridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Simplicial.SpaceBridge
#print axioms rowLeft
#print axioms encode_pullback
#print axioms straight_fiber
#print axioms decode_diagram
#print axioms Rel.of_zigzag
#print axioms genericFamilyComparison
#print axioms represented_weak
#print axioms diagramUnique
#print axioms spacesEquivalence
#print axioms mapping
#print axioms Transport.evaluation
#print axioms runs
#print axioms inducedEvaluation

open Lean in
run_meta do
  let env ← getEnv
  let roots := [`SpaceBridge]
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
    (``decode_diagram, [``decode_exists, ``smallRange, ``straight_fiber, ``family_left, ``rowLeft, ``smallFiber]),
    (``encode_pullback, [``encode_exists, ``classify, ``Nerve.coherent_left, ``smallNerve, ``smallSections]),
    (``Rel.of_zigzag, [``Rel.reverse, ``reflectSquare]),
    (``spacesEquivalence, [``decode_encode, ``encode_decode, ``genericFamilyComparison, ``diagramUnique, ``reflectCodes, ``liftBetween, ``rowExtend, ``counitLift, ``level, ``zeroUniversal, ``RSTT.Simplicial.DirectedUniverse.Inverse.code_path, ``verticalHomotopy, ``classifyUnique]),
    (``genericFamilyComparison, [``decode_diagram, ``Rel.down, ``Rel.of_zigzag]),
    (``represented_weak, [``represented, ``encode_pullback]),
    (``inducedEvaluation, [``Transport.evaluate, ``prism_map, ``Transport.Probe.target, ``Transport.Probe.act, ``RSTT.Simplicial.DirectedUniverse.Inverse.computes, ``RSTT.Simplicial.DirectedUniverse.Action.comparison, ``Transport.decodePoints, ``genericFamilyComparison]),
    (``Transport.evaluation, [``Transport.Probe.target, ``Transport.Probe.act, ``encode_pullback]),
    (``mapping, [``spacesEquivalence, ``fullyFaithful])]
  for (n, expected) in tests do
    let mut seen : NameSet := {}
    let mut todo := [n]
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      unless (`RSTT).isPrefixOf k do continue
      let some ci := env.find? k | continue
      let some v := ci.value? (allowOpaque := true) | continue
      todo := v.getUsedConstants.toList ++ todo
    for d in expected do
      unless seen.contains d do throwError "Proof of {n} no longer uses {d}"
    logInfo m!"Checked {expected.length} dependencies of {n}."
