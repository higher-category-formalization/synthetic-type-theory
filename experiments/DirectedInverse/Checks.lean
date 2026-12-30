import DirectedInverse
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RSTT.Simplicial.DirectedUniverse
open Lean

#print axioms Inverse.forward
#print axioms Inverse.left
#print axioms Inverse.slots
#print axioms Inverse.prescribed
#print axioms Inverse.chosenLift
#print axioms Inverse.pack_read
#print axioms Inverse.inverse
#print axioms Inverse.inverse_over
#print axioms Inverse.compare_lift
#print axioms Inverse.right_inverse
#print axioms Inverse.Sweep.solution
#print axioms Inverse.vertex_weak
#print axioms Inverse.Sweep.weak
#print axioms Inverse.left_inverse
#print axioms Inverse.directed_univalence
#print axioms Inverse.internal
#print axioms Inverse.witnesses
#print axioms Inverse.applies
#print axioms Inverse.recovers

run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`DirectedInverse).isPrefixOf env.header.moduleNames[idx.toNat]! then acc.push n else acc)
    (#[] : Array Name)
  for n in [``Inverse.left, ``Inverse.slots, ``Inverse.Sweep.weak, ``Inverse.right_inverse,
      ``Inverse.directed_univalence, ``Inverse.internal] do
    unless names.contains n do throwError "Missing declaration {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in DirectedInverse."

/- The result must use the actual action and both composites, including
the geometric witness for the left composite. -/
run_meta do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := #[``Inverse.internal]
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "Missing declaration {n}"
    todo := todo ++ c.type.getUsedConstants
    if let some body := c.value? (allowOpaque := true) then
      todo := todo ++ body.getUsedConstants
  for n in [``Action.comparison, ``Action.criterion, ``Action.chosen, ``Inverse.inverse,
      ``Inverse.Sweep.weak, ``Inverse.right_inverse, ``Inverse.left_inverse,
      ``Inverse.vertex_weak, ``Inverse.region_lift, ``Ordinary.second_triv] do
    unless seen.contains n do throwError "Missing proof dependency {n}"
  logInfo "Checked dependencies of the internal equivalence."
