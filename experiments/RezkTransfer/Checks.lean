import RezkTransfer
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.RezkComparison.Fillers
#print axioms toCriterion
#print axioms ofCriterion
#print axioms makeRezk
#print axioms forgetRezk
#print axioms makeGroup
#print axioms forgetAll
#print axioms sendsRefl

open Lean in
run_meta do
  let env ← getEnv
  let roots := [`RezkTransfer]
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
    (``makeRezk, [``ofCriterion, ``R.contract, ``R.sigma, ``R.prod, ``cmpL, ``cmpR, ``RSTT.Simplicial.Segal.theorem512]),
    (``forgetRezk, [``toCriterion, ``R.contract, ``R.sigma, ``R.prod, ``compareCell, ``RSTT.Simplicial.Segal.theorem512]),
    (``makeGroup, [``cmpL, ``cmpR, ``both]),
    (``sendsRefl, [``RSTT.RezkComparison.Internal.idtoisoBeta, ``RSTT.RezkComparison.Internal.identityIso])]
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
