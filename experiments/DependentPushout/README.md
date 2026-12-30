# Dependent elimination for three constructors

Run `lake env lean -j1 ../../experiments/DependentPushout/Examples.lean`
in [FlatParameters](../../formalization/FlatParameters/). The signatures
are in [Primitives](../../formalization/TriangulatedSyntax/TriangulatedSyntax/Primitives.lean).

## Design and checks

For a span B ← A → C write T for the existing pushout with inclusions
l and r. The first field is a path e(x) from l(f x) to r(g x) for every
x. For a motive D over T the target of restriction consists of

1. u over l,
2. v over r,
3. paths from transport of u(f x) along e(x) to v(g x).

Restriction uses the actual dependent action of the section on e(x).
Both the transport and that action are expressions in based J. The
primitive asserts contractibility of the fiber over each boundary. Its
center gives a section and **a path of the joint data**. This retains
the equation over the seam even when equality in D is proof relevant.
The contraction compares pairs consisting of extensions together with
their boundary paths. We added no judgmental computation for these terms.

The sum uses restriction to two branches. Truncation has an injection,
a proof of propositionality and restriction to the source for motives
with proposition-valued fibers. The inputs, motives and results in the
three rules use a common level i for each i. Elimination to higher
universes requires a separate justification.

First, the extended search procedure checked formation of the full
signatures without using any of the new constants. Its proofs of
`Every` shift both the universe parameters and the motive levels of J.
Then the experiment checked the three projected operations for pushouts
and the centers for sum and truncation. Only after that step did we
apply them to the declared constants. The old formation fragment
cannot type J and excludes all three constants. The interval
interpretation table likewise restricts itself to its original domain.

## Review

These are additional explicit primitive rules of the object theory.
Typing and closure under substitution follow in the open calculus.
The model still has to supply interpretations with stable computation.
In particular, using the new pushout principle on the three successive
pushouts of the walking isomorphism requires checking the two inverse
diagrams and their endpoints.
