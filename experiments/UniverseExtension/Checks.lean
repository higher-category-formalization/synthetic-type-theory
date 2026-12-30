import UniverseExtension
import Lean

open Lean RSTT.Simplicial.UniverseExtension

#print axioms deform
#print axioms retract_display
#print axioms largest
#print axioms replace_restriction
#print axioms extend
#print axioms equivalence_extension
#print axioms extend_trivial
#print axioms shrink_extend
#print axioms acyclic_horn
#print axioms extend_horn
#print axioms small_horn
#print axioms code_lifts
#print axioms extensions
#print axioms fibrant_codes
#print axioms codes_as_type
#print axioms extend_weak
#print axioms extend_rectangle
#print axioms wall_code_lifts
#print axioms trivial_codes
#print axioms Decode.align
#print axioms Decode.extend_coded
#print axioms Decode.extend_boundary

#print axioms weak_size
#print axioms Maps.extend_map
#print axioms Maps.witness_extension
#print axioms Maps.target_trivial
#print axioms Maps.detects_witness
#print axioms Maps.extend_witness
#print axioms Maps.second_trivial
#print axioms Maps.idToEquiv_beta
#print axioms Maps.idToEquiv_weak
#print axioms Maps.univalence
#print axioms Maps.univalence_witnesses
#print axioms Maps.univalent

#print axioms Weights.fib
#print axioms Weights.triv
#print axioms Vertical.start_triv
#print axioms Vertical.both_fib
#print axioms Vertical.valid
#print axioms Vertical.small
#print axioms Small.product
#print axioms Small.pi
#print axioms Small.sigma
#print axioms Codes.piClass
#print axioms Codes.idClass
#print axioms Codes.pi_pull
#print axioms Codes.first_pull
#print axioms Codes.second_pull
#print axioms Codes.apply_pull
#print axioms Codes.ext_beta
#print axioms Codes.ext_eta
#print axioms Codes.eliminate_pull
#print axioms Codes.curried_beta
#print axioms Codes.curried_pull
#print axioms Codes.basedJ
#print axioms VerticalUA.ua_beta
#print axioms VerticalUA.univalent
#print axioms VerticalUA.smallEquiv
#print axioms VerticalUA.ua
#print axioms VerticalUA.ua_witnesses
#print axioms CodedUA.any_weak
#print axioms CodedUA.classified_weak
#print axioms CodedUA.beta
#print axioms CodedUA.idToEquiv_weak
#print axioms CodedUA.ua

run_meta do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.UniverseExtension).isPrefixOf (privateToUserName n) then
      acc.push n
    else acc) (#[] : Array Name)
  if names.isEmpty then throwError "No universe extension declarations found"
  for n in names do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "{n} depends on {ax}"
  logInfo m!"Checked {names.size} universe extension declarations."
