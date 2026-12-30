import DirectedTriangle
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Simplicial.DirectedUniverse
open RSTT.Simplicial.DirectedUniverse.Triangle
open Lean

#print axioms Triangle.square_left
#print axioms Triangle.small
#print axioms Triangle.Corners.tagged
#print axioms Triangle.weak
#print axioms Triangle.spine_weak
#print axioms Triangle.trivial
#print axioms Triangle.segal_space
#print axioms Triangle.Based.composition
#print axioms Triangle.Two.directed_two
#print axioms Triangle.Two.triangle
#print axioms Triangle.Two.internal
#print axioms Triangle.Two.witnesses
#print axioms Triangle.Constant.classify

run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`DirectedTriangle).isPrefixOf env.header.moduleNames[idx.toNat]! then acc.push n else acc)
    (#[] : Array Name)
  for n in [``Triangle.segal_space, ``Triangle.trivial, ``Triangle.Two.triangle,
      ``Triangle.Based.composition, ``Triangle.Two.internal, ``Triangle.Constant.classify] do
    unless names.contains n do throwError "Missing declaration {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in DirectedTriangle."

/- Follow values from the proofs, without adding references merely present
in the statement of the root theorem. -/
run_meta do
  let env ← getEnv
  let roots := #[
    (``Triangle.segal_space, #[``Triangle.weak, ``Triangle.spine_weak, ``Triangle.square_left,
      ``Triangle.Corners.tagged, ``Inverse.vertex_weak, ``Inverse.code_path, ``Triangle.solution]),
    (``Triangle.Two.internal, #[``Triangle.Two.directed_two, ``Triangle.Two.pair_weak,
      ``Inverse.directed_univalence, ``Triangle.spine_weak]),
    (``Triangle.Two.triangle, #[``Triangle.Based.Acts.compose, ``Triangle.Based.compare,
      ``Triangle.Fill.lift, ``Triangle.Two.section_exists, ``Triangle.trivial, ``Inverse.chosenLift]),
    (``Triangle.Based.composition, #[``Triangle.Fill.lift, ``Triangle.Based.compare,
      ``Triangle.Based.Acts.chosen, ``Action.chosen]),
    (``Triangle.Constant.classify, #[``Triangle.Constant.product_left, ``Triangle.Constant.slide])]
  let mut count : Nat := 0
  for (root,expected) in roots do
    let mut seen : NameSet := {}
    let mut todo := #[root]
    while let some n := todo.back? do
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some c := env.find? n | throwError "Missing declaration {n}"
      if let some body := c.value? (allowOpaque := true) then
        todo := todo ++ body.getUsedConstants
    for n in expected do
      unless seen.contains n do throwError "Missing proof dependency {n} for {root}"
      count := count + 1
  logInfo m!"Checked {count} dependencies in {roots.size} proof bodies."
