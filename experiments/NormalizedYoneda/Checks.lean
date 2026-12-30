import NormalizedYoneda
import Lean.Util.CollectAxioms
import Lean.Elab.Command

#print axioms RSTT.NormalizedYoneda.recognition
#print axioms RSTT.NormalizedYoneda.adjust
#print axioms RSTT.NormalizedYoneda.extend
#print axioms RSTT.NormalizedYoneda.Cone.universalCone
#print axioms RSTT.NormalizedYoneda.uncorrected
#print axioms RSTT.NormalizedYoneda.normalizedWith
#print axioms RSTT.NormalizedYoneda.exists_comparison
#print axioms RSTT.NormalizedYoneda.atIdentity
#print axioms RSTT.NormalizedYoneda.atIdentity_weak
#print axioms RSTT.NormalizedYoneda.row_weak
#print axioms RSTT.NormalizedYoneda.Comparison.equivalence
#print axioms RSTT.NormalizedYoneda.Comparison.universal
#print axioms RSTT.NormalizedYoneda.yoneda
open Lean in
run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`NormalizedYoneda).isPrefixOf env.header.moduleNames[idx.toNat]!
      then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit."
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations."

/- Check the two logical directions separately. Identifying the action
uses transport. Proving invertibility also uses the transferred weak
equivalence and the HCFP comparison before correction. -/
open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``RSTT.NormalizedYoneda.atIdentity,
      [`RSTT.Corepresentation.Match.agrees, `RSTT.Corepresentation.point_motion,
       `RSTT.NormalizedYoneda.pushTransport],
      [`RSTT.BiEvaluation.point_weak, `RSTT.NormalizedYoneda.uncorrected]),
    (``RSTT.NormalizedYoneda.yoneda,
      [`RSTT.NormalizedYoneda.atIdentity, `RSTT.NormalizedYoneda.Comparison.universal,
       `RSTT.NormalizedYoneda.Comparison.equivalence, `RSTT.NormalizedYoneda.point_reach,
       `RSTT.NormalizedYoneda.extend, `RSTT.NormalizedYoneda.adjust,
       `RSTT.NormalizedYoneda.Cone.universalCone, `RSTT.NormalizedYoneda.uncorrected,
       `HigherToposTheory.areHomotopic_presheafYonedaRestriction,
       `RSTT.TwistedTransfer.realizes, `RSTT.BiEvaluation.point_weak,
       `RSTT.HorizontalSections.over, `RSTT.Simplicial.GrothAction.original,
       `RSTT.Simplicial.Split.External.Native.yonedaWeak],
      [])]
  for (n, expected, forbidden) in tests do
    let mut seen : NameSet := {}
    let mut todo := [n]
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      let some idx := env.getModuleIdxFor? k | continue
      let path := env.header.moduleNames[idx.toNat]!
      if [`Init, `Lean, `Std, `Mathlib, `Batteries].any (·.isPrefixOf path) then continue
      let some ci := env.find? k | continue
      todo := ci.type.getUsedConstants.toList ++ todo
      if let some v := ci.value? (allowOpaque := true) then
        todo := v.getUsedConstants.toList ++ todo
    for d in expected do
      unless seen.contains d do throwError "Missing {d} in {n}"
    for d in forbidden do
      if seen.contains d then throwError "Unexpected dependency of {n} on {d}"
    logInfo m!"Verified {expected.length} dependencies and {forbidden.length} exclusions of {n}."
