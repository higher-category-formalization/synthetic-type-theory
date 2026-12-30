import FinGeometry
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Simplicial.Split.External
open RSTT.Simplicial.Split RSTT.Simplicial.Segal
open LeanFormalizations.CompleteSegalSpaces

open RSTT.ClassifyingDiagram

#print axioms FinGeometry.inert_iff
#print axioms FinGeometry.active_iff
#print axioms FinGeometry.factor
#print axioms FinGeometry.push_seq
#print axioms FinGeometry.projection_inert
#print axioms FinGeometry.coordinates
#print axioms FinGeometry.fold_action
#print axioms FinGeometry.inert_action
#print axioms FinGeometry.swap_action
#print axioms FinGeometry.coherent_left
#print axioms FinGeometry.groupoids
#print axioms FinGeometry.left
#print axioms FinGeometry.Fiber.objIso
#print axioms FinGeometry.Groups.identify
#print axioms FinGeometry.Groups.yoneda
#print axioms FinGeometry.Groups.transport
#print axioms FinGeometry.Groups.starts
#print axioms FinGeometry.Groups.ends
#print axioms FinGeometry.Groups.over_edge
#print axioms FinGeometry.loop_action
#print axioms FinGeometry.evaluation
#print axioms FinGeometry.transport
#print axioms FinGeometry.loop
#print axioms FinGeometry.noNaturalOnHo

open Lean in
run_meta do
  let env ← getEnv
  let roots := [`FinGeometry]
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
  logInfo m!"Audited {names.size} declarations in FinGeometry."

/- Follow values including opaque proofs. Stop at external library declarations. -/
open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``FinGeometry.inert_iff,
      [``FinGeometry.orthogonal,
       ``FinGeometry.inert,
       ``FinGeometry.active,
       ``FinGeometry.factor]),
    (``FinGeometry.active_iff,
      [``FinGeometry.orthogonal,
       ``FinGeometry.inert,
       ``FinGeometry.factor]),
    (``FinGeometry.left,
      [``FinGeometry.groupoids,
       ``FinGeometry.coherent_left,
       ``FinGeometry.relative,
       ``FinGeometry.square,
       ``HigherToposTheory.isLeftFibration_nerveMap_grothendieck_forget]),
    (``FinGeometry.Groups.identify,
      [``FinGeometry.Fiber.objIso,
       ``FinGeometry.Fiber.bijective,
       ``FinGeometry.Strict.lift,
       ``FinGeometry.Strict.injective,
       ``Higher.zeroIso]),
    (``FinGeometry.evaluation,
      [``FinGeometry.Groups.yoneda,
       ``FinGeometry.groupoids,
       ``RelativeYoneda.join,
       ``Native.yonedaWeak]),
    (``FinGeometry.Groups.starts,
      [``FinGeometry.Transport.source,
       ``FinGeometry.Transport.first,
       ``FinGeometry.Groups.enter_eq]),
    (``FinGeometry.transport,
      [``FinGeometry.Groups.ends,
       ``FinGeometry.Transport.target,
       ``FinGeometry.Transport.last,
       ``FinGeometry.Groups.commutes]),
    (``FinGeometry.Groups.over_edge,
      [``FinGeometry.Transport.over,
       ``FinGeometry.Transport.projects]),
    (``FinGeometry.loop,
      [``FinGeometry.Groups.mappingLoop,
       ``FinGeometry.Groups.yoneda,
       ``Higher.detects,
       ``RelativeYoneda.sectionOf,
       ``FinGeometry.moved]),
    (``FinGeometry.noNaturalOnHo,
      [``FinGeometry.noNatural,
       ``FinGeometry.moved,
       ``FinGeometry.swap_action,
       ``FinGeometry.inert_action])]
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
