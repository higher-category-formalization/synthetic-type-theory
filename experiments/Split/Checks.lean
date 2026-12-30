import Trial
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean RSTT.Simplicial.Split

#print axioms beta
#print axioms eta
#print axioms transpose_pull
#print axioms transpose_lifts
#print axioms cartesian
#print axioms dependent_fib
#print axioms dependent_triv
#print axioms piBeta
#print axioms piEta
#print axioms lam_natural
#print axioms first_tuple
#print axioms second_tuple
#print axioms sumEta
#print axioms tuple_natural
#print axioms RSTT.Simplicial.Transfer.Reedy.compatible
#print axioms RSTT.Simplicial.Transfer.Reedy.bisimplicialSlicePullback_isLeftAdjoint
#print axioms split
#print axioms choose_paths
#print axioms Valid.solution
#print axioms basedJ
#print axioms Paths.congruent
#print axioms Paths.curried_beta
#print axioms Paths.curried_pull
#print axioms TypeOver.extension_pull
#print axioms Paths.external_internal
#print axioms Paths.internal_external
#print axioms Paths.contraction_iff
#print axioms local_trivial
#print axioms universal_contraction
#print axioms axiom46
#print axioms axiom46_pull
#print axioms Fibers.pack_unpack
#print axioms Fibers.unpack_pack
#print axioms Fibers.factor
#print axioms pi_trivial
#print axioms sum_trivial
#print axioms contr_trivial
#print axioms Fibers.equiv_iff
#print axioms Fibers.witnesses
#print axioms Restriction.restrict_pull
#print axioms Restriction.open_test
#print axioms Restriction.transfer55

run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    let u := privateToUserName n
    if (`RSTT.Simplicial.Split).isPrefixOf u || (`RSTT.Simplicial.Transfer.Reedy).isPrefixOf u then
      acc.push n else acc) (#[] : Array Name)
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Checked {names.size} declarations."
