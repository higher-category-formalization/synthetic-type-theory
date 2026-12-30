import GroupoidAxes
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.RezkComparison RSTT.RezkComparison.GroupoidAxes
open RSTT.Simplicial.Transfer.Reedy RSTT.YonedaBridge
open RSTT.ClassifyingDiagram.Higher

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
#print axioms Example.permutation_space
#print axioms Decoration.computes
#print axioms Decoration.trivial
#print axioms Decoration.permutation_diagonal

open Lean in
run_meta do
  let env ← getEnv
  let roots := [`GroupoidAxes]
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
  logInfo m!"Audited {names.size} declarations in GroupoidAxes."

/- Follow values including opaque proofs. Stop at external library declarations. -/
open Lean in
run_meta do
  let env ← getEnv
  let tests := [
    (``criterion, [``Groupoidal.theorem1010, ``left_iff]),
    (``axes, [``Axes.horizontal_natural, ``Axes.vertical_natural, ``Axes.horizontal_weak,
      ``Axes.vertical_weak, ``criterion]),
    (``levelwise_iff, [``level, ``Axes.horizontal_natural, ``Axes.vertical_natural, ``criterion]),
    (``Coherent.project_weak, [``Coherent.retract, ``Coherent.row_project, ``Axes.horizontal_weak]),
    (``Example.permutation_space, [``Groupoidal.theorem1010, ``Coherent.groupoidal,
      ``Coherent.retract, ``permutation, ``detects, ``zeroIso, ``criterion]),
    (``Decoration.permutation_diagonal, [``Decoration.kanDiagonal, ``Decoration.trivial,
      ``Decoration.assemble_chain, ``Decoration.chain_assemble,
      ``Decoration.at_code, ``Decoration.at_map, ``permutation, ``Coherent.retract])]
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
