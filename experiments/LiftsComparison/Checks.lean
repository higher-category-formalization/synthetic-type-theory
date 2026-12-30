import LiftsComparison
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Geometric
open Double Families Families.LiftComparison


#print axioms lift_unique
#print axioms LiftComparison.strict
#print axioms LiftComparison.agree
#print axioms LiftComparison.onNerve
#print axioms fromNerve
#print axioms on_from
#print axioms LiftComparison.criterion
#print axioms LiftComparison.wall

#print axioms Elements.transport
#print axioms Elements.value
#print axioms Elements.segal
#print axioms Elements.commute

#print axioms Representable.compare
#print axioms Representable.elements_arrows
#print axioms Representable.arrows_elements
#print axioms Representable.first_vertex
#print axioms OrdinaryYoneda.encode_decode
#print axioms OrdinaryYoneda.decode_encode
#print axioms OrdinaryYoneda.evaluation
#print axioms OrdinaryYoneda.inverse
#print axioms OrdinaryYoneda.evaluation_inverse
#print axioms OrdinaryYoneda.inverse_evaluation

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.Families.LiftComparison).isPrefixOf (privateToUserName n) then acc.push n else acc)
    (#[] : Array Name)
  for n in [``Representable.compare,
      ``Representable.elements_arrows,
      ``Representable.arrows_elements,
      ``Representable.first_vertex,
      ``OrdinaryYoneda.encode_decode,
      ``OrdinaryYoneda.decode_encode,
      ``OrdinaryYoneda.evaluation,
      ``OrdinaryYoneda.inverse,
      ``OrdinaryYoneda.evaluation_inverse,
      ``OrdinaryYoneda.inverse_evaluation,
      ``Elements.transport,
      ``Elements.value,
      ``Elements.segal,
      ``Elements.commute,
      ``lift_unique,
      ``LiftComparison.strict,
      ``LiftComparison.agree,
      ``LiftComparison.onNerve,
      ``fromNerve,
      ``on_from,
      ``LiftComparison.criterion,
      ``LiftComparison.wall] do
    unless names.contains n do throwError "Missing declaration {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{n} depends on unexpected axiom {ax}"
  logInfo m!"Checked {names.size} LiftComparison declarations."
