import ModalCodes
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.Simplicial.DirectedUniverse.Modal.OpenCodes

#print axioms eval_subst
#print axioms el_pull
#print axioms Product.denote_subst
#print axioms Product.denote_pull
#print axioms Edge.fixed
#print axioms Edge.roundTrip_pull
#print axioms Geometry.swap_source
#print axioms Geometry.compare_source
#print axioms Geometry.compare_target
#print axioms Geometry.edge_at_identities
#print axioms Geometry.flatPi_el
#print axioms Geometry.flatPi_pull
#print axioms Geometry.Obstruction.fibrant
#print axioms Geometry.Obstruction.flat_not_fibrant

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.DirectedUniverse.Modal.OpenCodes).isPrefixOf (privateToUserName n)
    then acc.push n else acc) (#[] : Array Name)
  for n in [``Code.identity, ``Code.compose, ``eval_subst, ``eval_pull,
      ``el_subst, ``el_pull, ``index_subst, ``index_pull,
      ``Product.identity, ``Product.compose, ``Product.decode,
      ``Product.denote_subst, ``Product.denote_pull, ``Edge.identity,
      ``Edge.compose, ``Edge.evaluation, ``Edge.fixed,
      ``Edge.roundTrip, ``Edge.roundTrip_pull,
      ``Geometry.swap, ``Geometry.swap_natural, ``Geometry.swap_target,
      ``Geometry.swap_source, ``Geometry.η_natural, ``Geometry.η_source,
      ``Geometry.η_target, ``Geometry.compare, ``Geometry.formula,
      ``Geometry.compare_pre, ``Geometry.compare_post, ``Geometry.compare_source,
      ``Geometry.compare_target, ``Geometry.swap_ne_reversal, ``Geometry.edge_at_identities,
      ``Geometry.flat_backward, ``Geometry.from_flat, ``Geometry.flatPi_el,
      ``Geometry.flatPi_pull, ``Geometry.ordinary_el, ``Geometry.Obstruction.fibrant,
      ``Geometry.Obstruction.flat_not_fibrant] do
    unless names.contains n do throwError "Missing {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in ModalCodes."
