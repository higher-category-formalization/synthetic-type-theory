import CubicalPilot
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open CubicalPilot TinyInterval.Derived

#print axioms positive
#print axioms negative
#print axioms rejected
#print axioms relative
#print axioms horns
#print axioms recognized
#print axioms excluded
#print axioms no_extensions
#print axioms keep_boundary
#print axioms generic
#print axioms comparison
#print axioms reindex


open Lean in
run_meta do
  let env ← getEnv
  let localDecl := fun n => match env.getModuleIdxFor? n with
    | none => false
    | some i => (`CubicalPilot).isPrefixOf env.header.moduleNames[i.toNat]!
  let names := env.constants.fold (fun acc n _ =>
    if localDecl n then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in CubicalPilot."

  let tests := [
    (``recognized, [``positive,``Selection.choose,``Selection.criterion], []),
    (``excluded, [``rejected,``Selection.recover], [``positive]),
    (``no_extensions, [``rejected,``negative,``Selection.criterion], []),
    (``keep_boundary, [``recognized,``Selection.relative], []),
    (``generic, [``Locus.relative,``relative], []),
    (``reindex, [``Selection.iff_cocartesian], [])]
  for (n, required, forbidden) in tests do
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
    for d in forbidden do
      if seen.contains d then throwError "Unexpected dependency of {n} on {d}"
  logInfo m!"Verified {tests.length} proof dependency tests."
