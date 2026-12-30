import DependentTransfer
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Simplicial.Split.External
open RSTT.Simplicial.Split RSTT.Simplicial.Segal
open LeanFormalizations.CompleteSegalSpaces


#print axioms DepTransfer.yoneda
#print axioms DepTransfer.curriedYoneda
#print axioms DepTransfer.extend
#print axioms DepTransfer.alongWeak
#print axioms DepTransfer.readBy
#print axioms DepTransfer.Curried.computes

open Lean in
run_meta do
  let env ← getEnv
  let roots := [`DependentTransfer]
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
    (``DepTransfer.yoneda, [``DepTransfer.along, ``DepTransfer.equivalence, ``Dependent.uncurried, ``Dependent.recover, ``DepTransfer.evalAt, ``VerticalSlice.transfer_iso, ``Meaning.weak, ``Input.left, ``Open.sound, ``RelativeYoneda.point_fibration]),
    (``DepTransfer.curriedYoneda, [``DepTransfer.Curried.along, ``DepTransfer.Curried.equivalence, ``Dependent.theorem95, ``DepTransfer.Curried.computes, ``DepTransfer.readBy, ``DepTransfer.Curried.pack, ``Probe.twiceAt, ``DepTransfer.Curried.evalAt, ``DepTransfer.alongWeakBy, ``VerticalSlice.square, ``Yoneda.evaluationAt]),
    (``DepTransfer.extend, [``DepTransfer.curriedYoneda, ``RelativeYoneda.extend])]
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
