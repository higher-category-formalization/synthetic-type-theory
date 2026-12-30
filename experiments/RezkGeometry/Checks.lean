import RezkGeometry
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.RezkComparison RSTT.Simplicial.Split RSTT.Simplicial.Split.Classified
open RSTT.Simplicial.Split.Parameter
#print axioms rezk_iff
#print axioms idtoiso_at
#print axioms compareIdentity
#print axioms discrete_iff
#print axioms group_iff
#print axioms transfer
#print axioms forward
#print axioms backward

open Lean in
run_meta do
  let env ← getEnv
  let roots := [`RezkGeometry]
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
    (``rezk_iff, [``css, ``valid_iff, ``FreeSegal.segalSpace, ``completeness, ``Fillers.makeRezk, ``Fillers.forgetRezk, ``RSTT.Simplicial.Segal.theorem512, ``criterion_test, ``comparison, ``Presentation.iso, ``Presentation.realize_diagram, ``Pasting.Finite.source_iff]),
    (``idtoiso_at, [``Fillers.sendsRefl, ``Internal.idtoisoBeta, ``Pasting.Finite.identity_at]),
    (``compareIdentity, [``basedPaths, ``path_trivial, ``Pasting.Finite.source_identity]),
    (``discrete_iff, [``Rays.local_iff, ``Rays.compare, ``Pasting.Finite.first_iff]),
    (``group_iff, [``External.Real.group_iff, ``all_arrows, ``edgeComparison, ``edge_group, ``factor, ``Groupoidal.edgeAmbient]),
    (``forward, [``External.Real.forward, ``External.Real.discreteSegal, ``Open.Relative.section46, ``External.Real.inverseContr, ``Internal.all, ``External.Uniform.valid]),
    (``backward, [``External.Real.backward, ``Internal.backward]),
    (``transfer, [``forward, ``backward, ``Rays.discrete, ``group])]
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
    if n == ``transfer then
      for d in [``Groupoidal.theorem1010, ``Groupoidal.complete, ``Groupoidal.discrete] do
        if seen.contains d then throwError "Transfer relies on the independent geometric proof {d}"
    for d in expected do
      unless seen.contains d do throwError "Proof of {n} no longer uses {d}"
    logInfo m!"Checked {expected.length} dependencies of {n}."
