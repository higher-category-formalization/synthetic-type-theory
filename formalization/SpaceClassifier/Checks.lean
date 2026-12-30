import SpaceClassifier
import DirectedUniverse
import UniverseExtension
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Simplicial.DirectedUniverse RSTT.Simplicial.DirectedUniverse.Completeness
#print axioms Completeness.unique
#print axioms Completeness.round
#print axioms paths
#print axioms retract
#print axioms weak
#print axioms restriction_triv
#print axioms complete
#print axioms css
#print axioms Completeness.finite

open Lean in
run_meta do
  let env ← getEnv
  let roots := [`InternalUniverse, `UniverseBridge, `Classifier, `UniverseExtension, `DirectedUniverse, `DirectedInverse, `DirectedTriangle, `SpaceCompleteness]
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
    (``paths, [``Completeness.round, ``Inverse.code_path, ``Ordinary.second_triv, ``Triangle.Based.Acts.compose, ``Action.trivial]),
    (``complete, [``restriction_triv, ``weak, ``paths, ``RSTT.RezkComparison.Ambient.weight]),
    (``css, [``complete, ``Triangle.segal_space]),
    (``Completeness.finite, [``css, ``RSTT.RezkComparison.a25])]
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
