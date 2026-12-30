import Simplicial
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open RSTT RSTT.Simplicial RSTT.Simplicial.Transfer

example (n : Nat) : Iso (standard n) (shape (simplex n)) := Simplex.iso n

example (d : Nat) (i : Fin (d+1)) :
    Square (Faces.into (fun j => j ≠ i)) (inclusion (hornInSimplex d i)) :=
  (Faces.except i).square

example (C : Cat) : Double.Inverse (Double.rs55 C.object) := C.rs55Inverse

#print axioms Interval.step_order
#print axioms shift_test
#print axioms Simplex.iso
#print axioms Faces.except
#print axioms hornSquare
#print axioms Double.compare55
#print axioms Double.restriction_test
#print axioms Double.a22_test
#print axioms Cat.rs55Inverse
#print axioms Cat.rs55Test
#print axioms Cat.inverse_diagonal
#print axioms Examples.distinct
#print axioms Examples.read_diagonal

open Lean in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    if (`RSTT.Simplicial.Transfer).isPrefixOf n then acc.push n else acc) (#[] : Array Name)
  unless names.contains `RSTT.Simplicial.Transfer.Double.compare55 &&
    names.contains `RSTT.Simplicial.Transfer.Cat.inverse_diagonal do
    throwError "Expected comparisons are missing"
  for n in names do
    for ax in ← collectAxioms n do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{n} depends on unexpected axiom {ax}"
  logInfo m!"Checked {names.size} simplicial transfer declarations."
