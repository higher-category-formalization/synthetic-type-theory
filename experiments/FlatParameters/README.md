# Open flat parameters, pilot review

The Lean 4.36.0 pilots used only the built objects of TriangulatedSyntax
and LICSModes, with one thread and asynchronous elaboration disabled.
The modules have moved to [FlatParameters](../../formalization/FlatParameters/).
[Examples](Examples.lean) exercises the public interface.

## Choice of context

Use the existing TT trees. A lock changes variable availability without
deleting positions in the telescope. Removing positions would change the
index of an earlier flat variable under an ordinary binder. The LICS
context carries the accessible suffixes. Its type field is immaterial for
this use, as verified by comparing variable judgments under arbitrary
locks with contexts having the same accessibility and different types.

The tests accept a flat pair of universe variables and a flat function
between their appropriate powers. They exclude three potential escapes
for ordinary assumptions, covering an occurrence nested under a binder,
the second parameter of the tiny witness, and an older variable beneath
a newer ordinary one. The positive lambda example retains the two flat
types while using the newest ordinary variable as input to the right
round trip.

## Choice of substitution

The old single-variable substitution and weakening coincide with special
cases of simultaneous reindexing. A substitution must type every accessible
component at the corresponding lock suffix. The proof of substitution
under a binder therefore uses weakening under a lock. At a flat slot the
single substitution requires its input under flat.

## Formulas checked

The counit action is the original composite with all open parameters
shifted across the new binders. The old type of the tiny witness agrees
with the new type on closed inputs. The inverse projects the center of
the contracted fiber. The left round trip uses the path from that center
to the canonical point in the fiber, followed by projection. Its two
endpoints reduce using the original TT rules.

For a flat family P on Xᴵ we form the total display and transpose its
projection. The experiment keeps P as a variable and specializes the
result at a fresh ordinary variable of X. Substitution of a point
computes the raw fiber formula. The comparison of section spaces in
LICS Lemma 10 is a further theorem.

Run `lake env lean -j1 -DElab.async=false ../../experiments/FlatParameters/Examples.lean`
from the built FlatParameters package.
