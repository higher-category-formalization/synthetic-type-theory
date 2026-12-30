import TriangulatedModel.ThickRelative
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.IntervalSite
#print axioms sorted_polynomial
#print axioms sorted_bounds
#print axioms Cover.finite
#print axioms Test.applies
#print axioms strict_unary
#print axioms local_polynomial
#print axioms local_inequality
#print axioms fromChains_local
#print axioms witness_iff
#print axioms local_application
#print axioms strict_failure
#print axioms Sections.unary
#print axioms Sections.right_local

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
    (``sorted_polynomial, [``sorted_eq,``comparable_pairs,``principal,``normal_base]),
    (``sorted_bounds, [``sorted_le,``base_upper,``sorted_polynomial]),
    (``Cover.finite, [``Cover.submap,``Cover.submap_injective,``Cover.Rule.extend]),
    (``Test.applies, [``Cover.sorted,``Cover.finite,``finitePoints,``coordinate]),
    (``strict_unary, [``Test.applies,``Cover.strict,``Cover.cancel,``sorted_bounds]),
    (``local_polynomial, [``Test.weak,``equation_covered,``normal_base,``sorted_eq]),
    (``local_inequality, [``Test.weak,``inequality_covered,``sorted_le]),
    (``fromChains_local, [``Cover.chain_cancellative,``comparison_iso,``transfer]),
    (``witness_iff, [``write_read,``withArg,``Power.uncurry]),
    (``local_application, [``local_unary,``Cover.weak_cancel,``Cover.preswap,``Cover.finite,
      ``Test.applies,``estimate_covered,``sorted_bounds,``comparable_pairs]),
    (``Sections.unary,[``Sections.sieve,``Sections.relative,``Sections.cancel,``Sections.comp,
       ``Sections.iso,``estimate_covered,``Cover.finite]),
    (``Sections.right_local,[``Sections.iso_of_pre,``Cover.chain_cancellative,``comparison_iso]),
    (``strict_failure,[``finish_zero,``visible])]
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
