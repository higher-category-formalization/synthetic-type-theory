import TriangulatedModel.ThickInternal
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.IntervalSite
#print axioms factors
#print axioms Test.covered_iff
#print axioms Test.descent_sections
#print axioms Test.iso_iff
#print axioms panel_sections
#print axioms global_strict
#print axioms local_iff
#print axioms comparison_detection
#print axioms pre_local
#print axioms section_iso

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
    (``factors,[``support_pair,``support_base,``support_total,``finitePoints,``factor_eq]),
    (``Test.covered_iff,[``factors,``sorted_comp]),
    (``Test.descent_sections,[``Test.covered_iff,``Sections.relative,``Cover.finite]),
    (``Test.iso_iff,[``Test.detects,``Test.strict_iff,``Test.descent,``stable]),
    (``panel_sections,[``panel_descent,``lifts_sorted,``factors,``Cover.sorted,``Sections.relative]),
    (``global_strict,[``Panel.glue_unique,``Panel.glue_restrict,``Panel.natural_extension,
      ``panel_descent,``Panel.point_eval]),
    (``local_iff,[``chain_separates,``global_strict,``local_unit_mono,``unit_stable]),
    (``comparison_detection,[``inverts_all,``local_unit_iso,``transfer,``stable]),
    (``pre_local,[``local_unit_iso,``Cover.chain_cancellative]),
    (``section_iso,[``pre_local,``Sections.iso_of_pre])]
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
