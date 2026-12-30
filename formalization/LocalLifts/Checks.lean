import LocalLifts
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Grothendieck Dual.LocalLifts

#print axioms comparison
#print axioms project_trivial
#print axioms localLift_criterion
#print axioms display_trivial_over
#print axioms families_pre
#print axioms relative
#print axioms contractible
#print axioms positive_boundary
#print axioms fixed_iff
#print axioms fixed_contractible
#print axioms point_contractible
#print axioms cleavages
#print axioms choices_contractible
#print axioms choices_extend

open Lean in
run_meta do
  let env ← getEnv
  let localDecl := fun n => match env.getModuleIdxFor? n with
    | none => false
    | some i => (`LocalLifts).isPrefixOf env.header.moduleNames[i.toNat]!
  let names := env.constants.fold (fun acc n _ =>
    if localDecl n then acc.push n else acc) (#[] : Array Name)
  unless names.size > 0 do throwError "No declarations to audit"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in LocalLifts."
  let tests := [
    (``localLift_criterion, [``project_trivial, ``selection_iff_section,
      ``HigherToposTheory.MarkedSSet.rlp_markedAnodyne_naturalHom], []),
    (``point_contractible, [``positive_boundary, ``HigherToposTheory.terminalPrismStage_isPushout,
      ``HigherToposTheory.isCartesianEdge_iff_hasLift_lastOuterHorn, ``space_trivial],
      [``project_trivial, ``display_trivial_over, ``fixed_edge, ``Dual.Selection.closed]),
    (``choices_extend, [``relative, ``project_trivial, ``Dual.Selection.closed], [])]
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
