import ReedyModal
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.Simplicial.DirectedUniverse.Modal.Resolved

#print axioms Flat.counit
#print axioms Flat.negative
#print axioms constLeft
#print axioms lastEnd
#print axioms flat_fib
#print axioms Introduction.universal
#print axioms Introduction.solvable
#print axioms Introduction.beta
#print axioms Introduction.natural
#print axioms pi_el
#print axioms pi_pull
#print axioms Lock.var_beta
#print axioms Lock.var_eta
#print axioms Lock.annotate_pull
#print axioms Lock.locked_elim
#print axioms Products.substitution
#print axioms Products.natural
#print axioms Rules.box_pull
#print axioms Rules.value
#print axioms Rules.intro_sub
#print axioms Rules.beta
#print axioms Rules.beta_flat
#print axioms Rules.sub_elim
#print axioms Rules.sub_elim_flat
#print axioms Pointed.natural
#print axioms Pointed.polymorphic_identity

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.DirectedUniverse.Modal.Resolved).isPrefixOf (privateToUserName n)
    then acc.push n else acc) (#[] : Array Name)
  for n in [``Flat.counit,
      ``Flat.negative,
      ``constLeft,
      ``lastEnd,
      ``flat_fib,
      ``Introduction.universal,
      ``Introduction.solvable,
      ``Introduction.beta,
      ``Introduction.natural,
      ``pi_el,
      ``pi_pull,
      ``Lock.var_beta,
      ``Lock.var_eta,
      ``Lock.annotate_pull,
      ``Lock.locked_elim,
      ``Products.substitution,
      ``Products.natural,
      ``Rules.box_pull,
      ``Rules.value,
      ``Rules.intro_sub,
      ``Rules.beta,
      ``Rules.beta_flat,
      ``Rules.sub_elim,
      ``Rules.sub_elim_flat,
      ``Pointed.natural,
      ``Pointed.polymorphic_identity] do
    unless names.contains n do throwError "Missing {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in ReedyModal."
