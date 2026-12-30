import TriangulatedModel.ThickFailure
import TriangulatedModel.ThickSeparation
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.IntervalSite
#print axioms Class.normal_iff
#print axioms Class.endpoints_iff
#print axioms full_not_separated
#print axioms not_detects
#print axioms not_upper
#print axioms flatEndpoints
#print axioms discrete_iff
#print axioms separate
#print axioms stable
#print axioms simplex_test
#print axioms derived_stable
#print axioms cylinder
#print axioms tiny_quillen
#print axioms function_fibrant
#print axioms RSTT.IntervalSite.failure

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
    (``Class.normal_iff, [``Class.chains_normal,``Class.all_standard,``TinyInterval.Derived.Shape.retract]),
    (``Class.endpoints_iff, [``Class.normal_detects,``Class.endpoints_separate,``normal_base]),
    (``not_detects, [``visible,``start_zero,``finish_zero]),
    (``not_upper, [``visible,``finish_zero]),
    (``full_not_separated, [``chain_zero,``incomparable]),
    (``flatEndpoints, [``global,``chain_rigid]),
    (``discrete_iff, [``cube_detection,``collapse_eq]),
    (``separate, [``cube_detection,``point_cube,``retract]),
    (``stable, [``comparison_iso,``comparable,``transfer]),
    (``simplex_test, [``right_lifts,``comparison_iso,``generated_stable]),
    (``derived_stable, [``includeChains]),
    (``cylinder, [``Power.curry_uncurry,``Power.uncurry_curry]),
    (``tiny_quillen, [``TinyInterval.Derived.change_quillen,``extend]),
    (``function_fibrant, [``vertical_fibration,``componentsVertical]),
    (``RSTT.IntervalSite.failure, [``family_injective,``start_zero,``finish_zero,``visible])]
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
