# Based elimination and conversion review

The pilot used Lean core with the same de Bruijn expressions as the
closed classifier tests. The raw grammar gained tags for the based
eliminator, flat elimination, the modal path comparison axiom and
univalence. The old inference procedure rejects those tags. The
new rules are in [FlatParameters](../../formalization/FlatParameters/).
The univalence tag has no typing rule in this pilot.

We tested the grammar and inference, then the renaming and substitution
laws of the motive, the conversion relation and both partial and full
application of J. The type of J binds the varying endpoint and a
path to that endpoint. `Judges.j` recovers the instantiated motive.

An initial version added unrestricted function η to raw conversion.
[Counterexample](Counterexample.lean) proves that any such extension
equates the identity types between constant functions with different
domains. The intermediate β expansion need not be well typed. For the
empty domain function extensionality identifies the constant functions
at the two endpoints. For the unit domain evaluation would then
identify the endpoints of the interval. Both endpoint formulas type
check and their raw trees differ. We removed this η rule before
integration. A typed extensionality rule needs a separate proof.

Run `lake env lean -j1 ../../experiments/Eliminators/Counterexample.lean`
from `formalization/FlatParameters`.
