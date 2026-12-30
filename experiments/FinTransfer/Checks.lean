import FinTransfer
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.FinStar

#print axioms Bridge.fullFaithful
#print axioms Bridge.preserves_id
#print axioms Bridge.preserves_seq
#print axioms Bridge.essentiallySurjective
#print axioms Bridge.inclusion
#print axioms Bridge.horizontal_transport
#print axioms Bridge.fold_transport
#print axioms Bridge.loop_transport
#print axioms Bridge.vertical_missing

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some idx =>
      if (`FinTransfer).isPrefixOf env.header.moduleNames[idx.toNat]! then acc.push n else acc)
    (#[] : Array Name)
  for n in [``Bridge.horizontal_transport, ``Bridge.fold_transport, ``Bridge.loop_transport,
      ``Bridge.essentiallySurjective, ``Bridge.vertical_missing] do
    unless names.contains n do throwError "Missing {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in FinTransfer."

/- Check proof dependencies through imported declarations, including opaque bodies. -/
open Lean Families.LiftComparison in
run_cmd do
  let env ← getEnv
  let tests := [
    (``Bridge.horizontal_transport, [``Bridge.inclusion, ``FinStar.move_eq, ``Elements.lift_map]),
    (``Bridge.fold_transport, [``ModalFin.Examples.fold_allowed, ``FinStar.fold, ``FinStar.move_eq]),
    (``Bridge.loop_transport, [``ModalFin.Examples.loop, ``FinStar.swap, ``FinStar.move_eq]),
    (``Bridge.vertical_missing, [``Bridge.inclusion, ``ModalFin.Examples.swap_nondegenerate])]
  for (root, required) in tests do
    let mut deps : NameSet := {}
    let mut work := #[root]
    while let some n := work.back? do
      work := work.pop
      if deps.contains n then continue
      deps := deps.insert n
      let some ci := env.checked.get.find? n | throwError "Missing declaration {n}"
      work := work ++ ci.type.getUsedConstants
      if let some body := ci.value? (allowOpaque := true) then
        work := work ++ body.getUsedConstants
    for n in required do
      unless deps.contains n do throwError "{root} does not use {n}"
  logInfo m!"Verified {tests.length} proof dependency checks."
