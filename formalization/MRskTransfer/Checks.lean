import MRskTransfer
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open MRsk
open RSTT.Simplicial.Split
open LeanFormalizations.CompleteSegalSpaces.YonedaArrowComparison

#print axioms Verified.line_eq
#print axioms Verified.vertex_eq
#print axioms Pinned.idHom
#print axioms Pinned.idHom_eq

/- Audit values on both sides of the comparison separately. Traversal
stops at imported mathematical APIs, while the axiom scan is transitive. -/
open Lean in
run_meta do
  let env ← getEnv
  let roots := [`MRsk, `MRskTransfer]
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some i =>
      if roots.any (·.isPrefixOf env.header.moduleNames[i.toNat]!) then acc.push n
      else acc) (#[] : Array Name)
  unless names.contains ``Pinned.idHom_eq do throwError "Missing transfer"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations across both packages."
  let source := [``Pinned.verified, ``Pinned.generated, ``replay_sound,
    ``elaborate_sound, ``check_sound, ``certify, ``Verified.typing]
  let tests := [
    (``Pinned.idHom, source ++ [``Verified.arrow, ``MRsk.Geometry.readHCFP,
      ``MRsk.Geometry.readVertex, ``MRsk.Geometry.based, ``MRsk.Geometry.readLine,
      ``MRsk.Geometry.readLine_endpoints, ``MRsk.Geometry.readSection,
      ``MRsk.Geometry.existsSection, ``Open.openTerm]),
    (``Pinned.idHom_eq, source ++ [``Verified.arrow_eq, ``MRsk.Geometry.readHCFP_eq,
      ``MRsk.Geometry.readVertex_eq, ``MRsk.Geometry.readLine_eq,
      ``MRsk.Geometry.readSection_congr, ``Open.Ext.openSection, ``Classified.idLine,
      ``Parameter.ArrowColumns.read_identity, ``Parameter.ArrowColumns.constant_form])]
  for (root, required) in tests do
    let mut seen : NameSet := {}
    let mut todo := [root]
    while let n :: rest := todo do
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      unless (`MRsk).isPrefixOf n || (`_private.MRskTransfer).isPrefixOf n do continue
      let some ci := env.find? n | continue
      let some v := ci.value? (allowOpaque := true) | continue
      todo := v.getUsedConstants.toList ++ todo
    if root == ``Pinned.idHom && seen.contains ``constantArrowPoint then
      throwError "The interpreted point already uses the comparison target"
    for k in required do
      unless seen.contains k do throwError "{root} no longer uses {k}"
    logInfo m!"Checked {required.length} dependencies of {root}."
