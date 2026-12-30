# Action of a function on reflexivity

The boundary of a dependent triangle uses primitive `ap`. Before this
experiment it had a typing rule but the conversion search could not
compute its value even on a reflexive path. The cubical interpretation
already defines the operation by based induction and proves the required
equation in `TriangulatedModel/FunctionPath.lean`, theorem
`Context.Family.ap_refl`. The new conversion is exactly that computation,
independent of the choice of boundary order proofs.

The pilot checked renaming, substitution, universe shift, a typed use of
the rule, a successful reduction and a negative test with a variable path.
The rule says nothing about the value on an arbitrary loop. The proof
still has to compare a loop in an order proposition to reflexivity before
using it. Replay with `lake env lean ../../experiments/PathComputation/Examples.lean`
from `formalization/FlatParameters`.
