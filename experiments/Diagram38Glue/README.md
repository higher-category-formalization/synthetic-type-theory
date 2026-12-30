# Gluing the reverse map of the flat diagram comparison

The pilot targets the arrow comparison used for LICS Corollary 38.
Every stage was checked before promotion to
`FlatParameters.Diagram38Equivalence` and its imports.

1. A flat target record supplies two names and a preservation
   witness. Recover the four tests from each name in the locked
   context, use Lemma 28 with the explicit unary locality hypothesis,
   and classify the glued family.
2. Construct one name with a fresh flat argument. Abstract over that
   argument to obtain the reverse map between the flattened types.
   The branch is stable under substitution. Evaluating the reverse
   map at an introduced record computes to the introduced code of
   the substituted name. A path to the glued family gives a path
   between the flat codes by name uniqueness and Axiom 3.
3. Given the two family-level computations, eliminate flat into the
   two identity types. Apply the internal quasi-inverse theorem to
   the actual map obtained by applying flat to the forward term.
   The computations are inputs to this criterion.

From `formalization/FlatParameters`, build
`FlatParameters.Diagram38Equivalence` then run
`lake env lean -j1 ../../experiments/Diagram38Glue/Examples.lean`.
The examples check arbitrary substitution and the equivalence with
its forward map fixed.
