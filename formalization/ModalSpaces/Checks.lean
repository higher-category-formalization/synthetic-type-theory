import ModalSpaces
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.Simplicial.DirectedUniverse.Modal

#print axioms product_fibration
#print axioms negative_domain
#print axioms not_backward
#print axioms Transport.backward_iff
#print axioms Transport.finish_test
#print axioms Transport.product_of_equivalence
#print axioms Transport.classified_product
#print axioms CodesPi.pi_el
#print axioms CodesPi.pi_pull
#print axioms CodesPi.beta
#print axioms CodesPi.eta
#print axioms CodesPi.lam_pull
#print axioms CodesPi.app_pull
#print axioms Directed.right
#print axioms Directed.left
#print axioms DU.eval_transport
#print axioms DU.path_subst
#print axioms DU.path_pull
#print axioms Opposite.backward
#print axioms Opposite.against
#print axioms Opposite.pi_pull

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.DirectedUniverse.Modal).isPrefixOf (privateToUserName n)
    then acc.push n else acc) (#[] : Array Name)
  for n in [``product_left, ``product_fibration, ``negative_domain, ``not_backward,
      ``Transport.backward_iff, ``Transport.independent, ``Transport.finish_test,
      ``Transport.classified_product, ``CodesPi.pi_el, ``CodesPi.pi_pull,
      ``CodesPi.beta, ``CodesPi.eta, ``CodesPi.lam_pull, ``CodesPi.app_pull,
      ``Relative.reflect, ``Directed.right, ``Directed.left, ``DU.Expr.identity,
      ``DU.Expr.compose, ``DU.eval_subst, ``DU.eval_pull, ``DU.eval_transport,
      ``DU.path_subst, ``DU.path_pull, ``Opposite.backward, ``Opposite.against,
      ``Opposite.pi_pull, ``Opposite.index_subst, ``Opposite.beta, ``Opposite.eta,
      ``Opposite.intro_pull, ``Opposite.read_pull] do
    unless names.contains n do throwError "Missing {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in ModalSpaces."
