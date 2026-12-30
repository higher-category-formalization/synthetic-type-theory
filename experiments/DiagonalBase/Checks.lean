import DiagonalBase
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT.Simplicial.DiagonalBase

#print axioms component
#print axioms semantics
#print axioms all_points
#print axioms all_topes
#print axioms isolated
#print axioms rigid
#print axioms square_types
#print axioms unequal
#print axioms separated
#print axioms in_square
#print axioms failure_of_cancellation

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.DiagonalBase).isPrefixOf (privateToUserName n) then acc.push n else acc)
    (#[] : Array Name)
  for n in [``component, ``semantics, ``rigid, ``separated, ``in_square, ``failure_of_cancellation, ``unequal, ``square_types] do
    unless names.contains n do throwError "Missing {n}"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{n} depends on {ax}"
  logInfo m!"Audited {names.size} declarations in DiagonalBase."
