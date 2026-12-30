# Testing the modal rules

The pilot ran against Lean core before the modules moved to
[LICSModes](../../formalization/LICSModes/). To check the independent client
from the package directory, run

```sh
lake build
lake env lean -j1 Checks.lean
lake env lean -j1 ../../experiments/LICSModes/Examples.lean
```

## Review 1 — presentation and open substitution

The published §2.3 presentation omits op following a constant mode on
its right. Monotonicity and the involution force both values. Testing
the two equations in an arbitrary ordered monoid gave the four-element
diamond in `Mode`. A single lock flag would lose the distinction between
a variable under op and one under two opposite locks. The pilot therefore
uses an upward-closed set of future suffixes, as in Multimodal. The
syntactic criterion `available` checks that conversion cannot bypass it.

For the negative test of the older calculus, the pilot imported only
`ModalSTT.Syntax` for the bit invariant, then `ModalSTT.TwoBinders` to
apply it. The integrated [closed obstruction](../../formalization/ModalSTT/ModalSTT/TwoBindersObstruction.lean)
shows that a general inverse equation cannot be demanded of the old
syntax. In the new calculus, J has a two-variable motive directly.
`selfPath_J` in [Examples.lean](Examples.lean) depends on the second
variable and checks without any fresh signature slot.

## Review 2 — admissibility and soundness

The pilot separated two notions of substitution. A tuple typed at all
accessible suffixes suffices to act on derivations. An unused variable
behind a permanent flat lock can escape such a check. For the stronger
claim that a tuple sends an entire semantic environment to another valid
environment, the pilot uses `Morph`. It has projection, pairing, keys,
locks, identity and composition.

Finite function graphs are enumerated by dependent products and checked
against their own lookup tables. The check ensures η even on a list of
inputs with duplicates. `Finite.noFalsePath` tests the distinction of
the two booleans in the presence of all the modal path constructors.
There is no interval, hierarchy of universes or tiny right adjoint in
this finite model.

## Review 3 — elimination and integration

The computation of `Dense.modal` specializes the weakened motive and
branch of the actual elimination rule. `Dense.comp` and `Dense.unique`
then compare the two interpretations of a composite lock. The client
checks op twice, sharp after flat, change of modality along a cell,
application and dependent β. All declarations under `RSTT.LICS` go
through the package axiom audit.

## Handoff for open flat parameters

For Axiom 8, the closed fragment of TriangulatedSyntax uses an empty
context for `flat`, `introFlat`, `mapFlat`, `reprT`, `eps` and both
inputs to `tiny`. To admit flat parameters, preserve context length and
replace that premise by a lock. Keep the existing variable indices and
test access in both the variable rule and the checker. In particular a
flat declaration stays available under this lock. An ordinary declaration
fails the check. The same access test is needed for every substitution
into those premises.

The level notation `Form := Nat → Expr` requires one more adjustment.
A constant function returning a raw term is valid for closed arguments.
For an argument already open in the ambient context, its value at
additional depth k must be weakened k times. Otherwise a binder in the
definition of the map can capture an ambient variable. Preserve the
same representing type and counit for every test object B. The tested
map must be induced by this counit after exponentiation by the interval.
The connection still requires separate validation of Axiom 8.
