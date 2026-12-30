module

import all TriangulatedModel.ThresholdFaces
import all TriangulatedModel.ThresholdProbe
import all TriangulatedModel.ThresholdFamily
import all TriangulatedModel.Threshold
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Threshold
#print axioms Tests.coordinate
#print axioms Tests.le_of_vertices
#print axioms Tests.normal
#print axioms Tests.endpoint_detection
#print axioms Tests.unary
#print axioms Probe.branches
#print axioms Readings.comparison
#print axioms Readings.local_bounds
open Lean in
run_meta do
  let env ← getEnv
  let localDecl := fun n => match env.getModuleIdxFor? n with
    | none => false
    | some i => (`TriangulatedModel).isPrefixOf env.header.moduleNames[i.toNat]! ||
        (`CubicalReflection).isPrefixOf env.header.moduleNames[i.toNat]!
  let names := env.constants.fold (fun acc n _ =>
    if localDecl n then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations."
  let tests : List (Name × List Name) := [
    (``Tests.cut,[``Simplex.erase_insert,``Simplex.inserted,``Tests.compare,``Tests.delete]),
    (``Tests.coordinate,[``Tests.bound_or_coordinate,``Tests.above,``Tests.below,``Tests.cut,``Tests.endpoints]),
    (``Tests.le_of_vertices,[``Tests.coordinate,``Simplex.decreasing]),
    (``Tests.normal,[``Tests.determined,``Tests.ordered,``Tests.Family.vertex,``Tests.Family.apply]),
    (``Tests.endpoint_detection,[``Tests.normal,``Tests.coordinate]),
    (``Tests.unary,[``Tests.normal,``Tests.endpoints_le,``Tests.ordered]),
    (``Probe.branches,[``Probe.simplex_iso,``Probe.reflected,``Probe.select,``Probe.tiny,
      ``Probe.retract,``RSTT.Threshold.union]),
    (``Readings.comparison,[``Probe.branches,``Faces.localizes,``Faces.pushout,
      ``Readings.pair,``Readings.left,``Readings.right]),
    (``Readings.local_bounds,[``Readings.comparison,``Tests.unary,``Tests.coordinate,``Probe.select])]
  for (n, required) in tests do
    let mut seen : NameSet := {}
    let mut todo := [n]
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      unless localDecl k do continue
      let some ci := env.find? k | continue
      todo := ci.type.getUsedConstants.toList ++ todo
      if let some v := ci.value? (allowOpaque := true) then
        todo := v.getUsedConstants.toList ++ todo
    for d in required do
      unless seen.contains d do throwError "Missing {d} in {n}"
  logInfo m!"Verified {tests.length} proof dependency tests."
