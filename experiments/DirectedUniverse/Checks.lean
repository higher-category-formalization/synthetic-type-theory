import DirectedUniverse
import Lean

open Lean RSTT.Simplicial.DirectedUniverse

#print axioms test_iff
#print axioms generic_left
#print axioms classified
#print axioms classified_covariance
#print axioms V.slide
#print axioms V.reflects_left
#print axioms fibrant
#print axioms internal
#print axioms generic_covariant
#print axioms embed_mono
#print axioms embed_fib
#print axioms classified_name
#print axioms covariance_name
#print axioms Obstruction.fixed
#print axioms Obstruction.endpoints
#print axioms Obstruction.no_arrow
#print axioms Obstruction.separates
#print axioms Variance.not_closed
#print axioms Sums.closed
#print axioms Sums.sigma_pull
#print axioms Sums.tuple_pull
#print axioms Parameters.forget_name
#print axioms Parameters.pi_pull
#print axioms Parameters.sigma_pull
#print axioms Parameters.from_to
#print axioms Parameters.to_from
#print axioms Parameters.lam_pull
#print axioms Ordinary.second_triv
#print axioms Ordinary.ua_beta
#print axioms Ordinary.univalence
#print axioms Ordinary.witnesses
#print axioms Action.any_lift
#print axioms Action.evaluate
#print axioms Action.apply_at
#print axioms Action.criterion
#print axioms Action.witness_space

run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.DirectedUniverse).isPrefixOf (privateToUserName n) then
      acc.push n
    else acc) (#[] : Array Name)
  if names.isEmpty then throwError "No directed universe declarations found"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Checked {names.size} directed universe declarations."
