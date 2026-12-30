import NerveYoneda
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.Simplicial.Transfer.NerveYoneda

#print axioms Cylinder.square
#print axioms Discrete.starts
#print axioms StartLift.discrete
#print axioms Discrete.discrete_starts
#print axioms StartLift.starts_discrete
#print axioms nerve_criterion

#print axioms Family.elementComparison
#print axioms Family.starts
#print axioms Family.transport_value
#print axioms Family.transport_map
#print axioms Family.read_realize
#print axioms Family.realize_read
#print axioms Discrete.starts_action
#print axioms Discrete.comparison
#print axioms Discrete.over_inverse

#print axioms Contraction.extend_evaluate
#print axioms Contraction.evaluate_extend
#print axioms cone_action
#print axioms contract_over
#print axioms Yoneda.induction_beta
#print axioms Yoneda.induction_eta
#print axioms Yoneda.realized_evaluation
#print axioms Yoneda.realized_inverse
#print axioms Yoneda.evaluation_inverse
#print axioms Yoneda.inverse_evaluation
#print axioms Yoneda.full_display
#print axioms Yoneda.faithful
#print axioms Yoneda.Initial.eta
#print axioms Yoneda.representable_iff

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.Transfer.NerveYoneda).isPrefixOf (privateToUserName n) then acc.push n else acc)
    (#[] : Array Name)
  for n in [``Discrete.starts, ``StartLift.discrete, ``nerve_criterion,
      ``Family.elementComparison, ``Family.starts, ``Family.transport_value, ``Family.read_realize,
      ``Family.realize_read, ``Discrete.starts_action, ``Discrete.comparison,
      ``Yoneda.induction_eta, ``Yoneda.induction_beta, ``Yoneda.realized_inverse,
      ``Yoneda.inverse_evaluation, ``Yoneda.evaluation_inverse, ``Yoneda.representable_iff] do
    unless names.contains n do throwError "Missing declaration {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{n} depends on unexpected axiom {ax}"
  logInfo m!"Checked {names.size} nerve Yoneda declarations."
