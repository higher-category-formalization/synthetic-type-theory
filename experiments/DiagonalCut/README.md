# A zero cut of a dependent diagonal test

Suppose a small family D on the two-simplex has simplicial fibers
and satisfies the dependent diagonal test. Under the local unary
rule, replacing D(i,j) by the function type from k(i) = 0 to D(i,j)
preserves that test for every interval endomorphism k.

## Experiment

The restriction to the subobject j = i computes the same test as
restriction along the interval diagonal. Evaluation of sections
over this subobject on canonical diagonal points is an equivalence.
Equality detection uses induction on dependent pairs, uniqueness
of the coordinate equality witness, and function extensionality.
To construct preimages, transport along the comparison between the
canonical and given points, removing its restriction loop first.
This comparison works for any small family D.

## Integration

The zero fiber of the first coordinate lies in the diagonal because
j ≤ i and i = 0 imply j = 0. Apply the two local bounds to k at i.
Together with simpliciality of D(i,j), they supply the hypotheses
of the local cut theorem. Use the diagonal comparison twice, once
for D and once for the cut family. The final statement uses the
original `TT.simplex` and `TT.diagonal`.

## Downstream checks

One client specializes k to the identity, cutting at the initial
vertex. Another uses the constant zero map under a flat lock.
The build passed 1,291 jobs. The audit covered 10,524 declarations
and verified seven proof dependencies.

From `formalization/FlatParameters` run

```sh
lake build FlatParameters.DiagonalCut
lake env lean -j1 ../../experiments/DiagonalCut/Examples.lean
lake env lean -j1 ../../experiments/DiagonalCut/Checks.lean
```
