import GroupoidTransfer
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Simplicial.Split.External
open RSTT.RezkComparison

#print axioms Real.relative46
#print axioms Real.discreteSegal
#print axioms Real.inverseContr
#print axioms Real.forward
#print axioms Real.backward
#print axioms Real.theorem1010
#print axioms Real.group_iff

open Lean in
run_meta do
  let env ← getEnv
  let roots := [`GroupoidTransfer]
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
    (``Real.discreteSegal,
      [``Real.squareContr, ``Real.relative46,
       ``RSTT.Simplicial.Split.Open.Relative.section46,
       ``RSTT.Simplicial.Segal.Corner.retract, ``RSTT.Simplicial.Segal.fromGeneric]),
    (``Real.inverseContr,
      [``Internal.common, ``Internal.Common.preGeneric, ``Internal.Common.postGeneric,
       ``Real.cancelFiber, ``Assumptions.extensionality, ``Uniform.valid,
       ``Real.equivalence, ``RSTT.Ordinary.Inverse.fiber]),
    (``Real.forward,
      [``Real.discreteSegal, ``Real.inverseContr, ``Internal.generic, ``Triples.contract,
       ``Internal.all, ``Fillers.pairGroup]),
    (``Real.backward,
      [``Internal.backward, ``Triples.retract]),
    (``Real.theorem1010,
      [``Real.forward, ``Real.backward]),
    (``Real.group_iff,
      [``Fillers.forgetEvery, ``Fillers.forgetAll, ``Fillers.makeGroup,
       ``RSTT.Simplicial.Segal.theorem512])]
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
