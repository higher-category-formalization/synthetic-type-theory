import TinyIntervalPilot
import Lean.Util.CollectAxioms
import Lean.Elab.Command

#print axioms TinyInterval.Pilot.no_cover
#print axioms TinyInterval.Pilot.test_top
#print axioms TinyInterval.Pilot.test_bot

#print axioms TinyInterval.Pilot.local_selection
#print axioms TinyInterval.Walking.geometry
#print axioms TinyInterval.Walking.factors
#print axioms TinyInterval.Walking.no_S_code
#print axioms TinyInterval.Walking.noninvertible

#print axioms TinyInterval.Boundary.different
#print axioms TinyInterval.Boundary.distinct
#print axioms TinyInterval.Boundary.obstruction
#print axioms TinyInterval.Diamond.vertex_lifts
#print axioms TinyInterval.Diamond.no_factor
#print axioms TinyInterval.Diamond.no_cocartesian

#print axioms TinyInterval.ReflectionExample.missing
#print axioms TinyInterval.ReflectionExample.inverse
#print axioms TinyInterval.ReflectionExample.onto_square
#print axioms TinyInterval.ReflectionExample.added
#print axioms TinyInterval.ReflectionExample.nonlocal

open Lean in
run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if [`TinyIntervalPilot, `ClassifierPilot, `WalkingPilot,
          `BoundaryPilot, `DiamondPilot, `ReflectionPilot].contains env.header.moduleNames[idx.toNat]!
      then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit."
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations."

open Lean TinyInterval in
run_meta do
  let env ← getEnv
  let tests := [
    (``Reflection.reflect_into, [``Reflection.universal, ``Reflection.simplicial_iff,
      ``Reflection.many, ``Reflection.combine, ``Reflection.probe_iff,
      ``Reflection.chainProjection_chain]),
    (``Reflection.simplicial_L, [``Reflection.Probe.split,
      ``Reflection.local_of_separated, ``Reflection.separated]),
    (``ReflectionExample.added, [``ReflectionExample.missing, ``ReflectionExample.onto_square,
      ``Reflection.universal, ``Reflection.local_cube]),
    (``Test.coverage, [``Map.Trivial.rightN, ``power_injective, ``Test.unique,
      ``Test.transpose_section, ``unmateN_mateN, ``mateN_unmateN]),
    (``Boundary.different, [``Test.coverage, ``Map.Trivial.baseChange,
      ``Labels.source_trivial, ``Boundary.endpoints]),
    (``Ordered.classify, [``Classifier.classifyCat, ``Ordered.local_unique, ``Ordered.promote,
      ``Classifier.Selected.square, ``Ordered.least, ``Ordered.outer]),
    (``Ordered.cocartesian_iff, [``Ordered.inner, ``Ordered.geometry]),
    (``Diamond.no_factor, [``Diamond.no_selection, ``Ordered.promote, ``Classifier.Selected.square])]
  for (n, required) in tests do
    let mut seen : NameSet := {}
    let mut todo := [n]
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      unless (`TinyInterval).isPrefixOf (privateToUserName k) do continue
      let some ci := env.find? k | continue
      if let some v := ci.value? (allowOpaque := true) then
        todo := v.getUsedConstants.toList ++ todo
    for d in required do
      unless seen.contains d do throwError "Missing {d} in proof of {n}"
  logInfo m!"Verified {tests.length} proof dependency tests."
