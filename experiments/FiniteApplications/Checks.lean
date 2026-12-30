import FiniteApplications
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.RezkComparison
open RSTT.Simplicial.Split.Parameter.Pasting
open RSTT.ClassifyingDiagram

#print axioms FiniteApplication.finite
#print axioms FiniteApplication.row
#print axioms FiniteApplication.criterion
#print axioms FiniteApplication.first
#print axioms FiniteApplication.edge
#print axioms FiniteApplication.groupoid
#print axioms FiniteApplication.skeleton
#print axioms FiniteApplication.allPointed
#print axioms FiniteApplication.finiteSkeleton
#print axioms FiniteApplication.finiteAll

open Lean in
run_meta do
  let env ← getEnv
  let roots := [`FiniteApplications]
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if roots.any (·.isPrefixOf env.header.moduleNames[idx.toNat]!)
      then acc.push n else acc) (#[] : Array Name)
  if names.isEmpty then throwError "No declarations selected"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in FiniteApplications."

/- Follow values including opaque proofs. Stop at external library declarations. -/
open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``FiniteApplication.finiteSkeleton,
      [``FiniteApplication.finite,
       ``Finite.sourceIso,
       ``finite_source,
       ``RSTT.ClassifyingDiagram.complete]),
    (``FiniteApplication.finiteAll,
      [``FiniteApplication.finite,
       ``Finite.sourceIso,
       ``finite_source]),
    (``FiniteApplication.criterion,
      [``FiniteApplication.row,
       ``Groupoidal.theorem1010]),
    (``FiniteApplication.first,
      [``FiniteApplication.criterion,
       ``Finite.firstIso]),
    (``FiniteApplication.edge,
      [``FiniteApplication.first,
       ``Finite.edgeIso,
       ``Finite.source_edge,
       ``FiniteApplication.finite,
       ``Groupoidal.edgeAmbient]),
    (``FiniteApplication.allPointed,
      [``FiniteApplication.notGroupoid,
       ``FiniteApplication.criterion,
       ``RSTT.ClassifyingDiagram.Pointed.equivalence])]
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
