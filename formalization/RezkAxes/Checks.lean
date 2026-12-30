import RezkAxes
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.RezkComparison RSTT.RezkComparison.GroupoidAxes
open RSTT.Simplicial.Transfer.Reedy RSTT.YonedaBridge

#print axioms Axes.comparison
#print axioms Axes.vertical_weak
#print axioms Axes.horizontal_weak
#print axioms criterion
#print axioms verticalKan
#print axioms horizontalKan
#print axioms GroupoidAxes.vertical
#print axioms GroupoidAxes.horizontal
#print axioms changeLevel
#print axioms levelwise_iff
#print axioms axes
#print axioms Coherent.embed_natural
#print axioms Coherent.retract
#print axioms Coherent.project_weak
#print axioms Coherent.object_projection

open Lean in
run_meta do
  let env ← getEnv
  let roots := [`RezkAxes, `YonedaBridge.Axes, `GroupoidAxes.Comparison, `GroupoidAxes.Restriction]
  for root in roots do
    unless env.header.moduleNames.contains root do throwError "Missing module {root}"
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
  logInfo m!"Audited {names.size} declarations in RezkAxes."

/- Follow values including opaque proofs. Stop at external library declarations. -/
open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``Axes.vertical_weak, [``Axes.comparison, ``Axes.horizontalFirst]),
    (``Axes.horizontal_weak, [``Axes.comparison, ``Axes.flipIso]),
    (``criterion, [``Groupoidal.theorem1010, ``left_iff]),
    (``axes, [``Axes.horizontal_natural, ``Axes.vertical_natural, ``Axes.horizontal_weak,
      ``Axes.vertical_weak, ``criterion]),
    (``levelwise_iff, [``level, ``Axes.horizontal_natural, ``Axes.vertical_natural, ``criterion]),
    (``Coherent.project_weak, [``Coherent.retract, ``Coherent.row_project, ``Axes.horizontal_weak]),
    (``Coherent.embed_natural, [``Axes.horizontal_natural, ``Coherent.row_project, ``Coherent.projection]),
    (``Coherent.object_projection, [``Coherent.project_weak, ``Coherent.groupoidal,
      ``GroupoidAxes.vertical, ``Groupoidal.theorem1010])]
  for (n, expected) in tests do
    let mut seen : NameSet := {}
    let mut todo := [n]
    while let k :: rest := todo do
      todo := rest
      if seen.contains k then continue
      seen := seen.insert k
      unless (`RSTT).isPrefixOf k do continue
      if let some ci := env.find? k then
        if let some v := ci.value? (allowOpaque := true) then
          todo := v.getUsedConstants.toList ++ todo
    for d in expected do
      unless seen.contains d do throwError "Proof of {n} no longer uses {d}"
    logInfo m!"Checked {expected.length} dependencies of {n}."
