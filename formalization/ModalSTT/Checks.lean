import ModalSTT
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.Simplicial.DirectedUniverse.Modal.Resolved

#print axioms dependent_objectwise
#print axioms flatPi_pull
#print axioms World.freeze_comp
#print axioms World.fresh_pair
#print axioms World.recBox_reindex
#print axioms World.recLocked_reindex
#print axioms World.counit_reindex
#print axioms World.sound
#print axioms World.TwoBinders.agrees
#print axioms World.TwoBinders.natural
#print axioms World.TwoBinders.eval_eliminate
#print axioms World.TwoBinders.realize
#print axioms RSTT.ModalSTT.TwoBinders.combine_typed
#print axioms RSTT.ModalSTT.NoInverse.invariant
#print axioms RSTT.ModalSTT.TwoBinders.closed_obstruction
#print axioms RSTT.ModalSTT.TwoBinders.Comparison.typed
#print axioms RSTT.ModalSTT.TwoBinders.Comparison.beta
#print axioms RSTT.ModalSTT.TwoBinders.scoped_regular
#print axioms World.pathInd_natural
#print axioms World.eval_extract
#print axioms World.actual_beta
#print axioms World.actual_core
#print axioms World.restrict
#print axioms RSTT.ModalSTT.Derives.extract_beta
#print axioms RSTT.ModalSTT.Derives.instantiate

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.DirectedUniverse.Modal.Resolved).isPrefixOf (privateToUserName n)
    || (`RSTT.ModalSTT).isPrefixOf (privateToUserName n)
    then acc.push n else acc) (#[] : Array Name)
  for n in [``dependent_objectwise,
      ``flatPi_pull,
      ``World.freeze_comp,
      ``World.fresh_pair,
      ``World.sound,
      ``World.pathInd_natural,
      ``World.eval_extract,
      ``World.actual_beta,
      ``World.actual_core,
      ``World.restrict,
      ``RSTT.ModalSTT.Derives.extract_beta,
      ``RSTT.ModalSTT.TwoBinders.closed_obstruction,
      ``RSTT.ModalSTT.Derives.instantiate] do
    unless names.contains n do throwError "Missing {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in ModalSTT."
