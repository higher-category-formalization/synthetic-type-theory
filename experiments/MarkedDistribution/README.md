# Distributing matching data in a dependent sum

Import `FlatParameters.MarkedDisplay` and open
`RSTT.FlatParameters.Derivation`. This is the pointwise calculation
for the chosen edges of [directed gluing](../GluingLifts/README.md).

For small W and x in A write M(W,A,x) for Σ y:A, W → (y=x).
For D over A, t in D(x) and m=(y,h) in M(W,A,x), put

    N(W,D,x,t,m) = Σ r:D(y), Π i:W, transport D (h i) r = t.

The following are object-language equalities of small types.

* `MarkDistribution.sumTyped` expresses M(W,Σ y:A,D(y),(x,t)) as
  Σ m:M(W,A,x), N(W,D,x,t,m).
* `MarkDistribution.displayTyped` expresses M(W,Σ y:A,Q→D(y),z) as
  Σ m:M(W,A,z.1), Π q:Q, N(W,D,z.1,z.2(q),m).
* `MarkDistribution.fiberTyped` takes D(y) to be the homotopy fiber of f from
  B to A over y. It identifies M(W,B,t.1) with
  Σ m:M(W,A,x), N(W,D,x,t,m).

These statements are uniform in small W and Q. The application to
a triangle (i,j) takes W to be j=0 and Q to be k(i)=0. Orthogonality
under diagonal restriction is a separate step.

## Pilot review

1. `Distribute.splitTyped` certifies the map from a product of sums to
   a sum of dependent products. One triangle uses componentwise pair
   eta. The other uses dependent homotopy induction, which keeps the
   witness in the second component. `Distribute.lawTyped` passes to
   type equality by univalence.
2. `MarkDistribution.identifyTyped` applies `PairPaths.proofTyped0` under W.
   Split the product, exchange the two independent sums and reassociate.
   This retains a separate transport witness for every i in W.
3. `MarkDistribution.transportReady` uses J and the equivalence of paths of
   functions with homotopies. Exchanging products and reversing
   distribution gives `MarkDistribution.powerTyped`. For the fiber specialization,
   `MarkDistribution.eraseTyped` proves that the total space of all fibers is
   equivalent to the domain by dependent elimination. Equivalence
   induction into the next universe transports the marked point.

## Reproduction

The pilot modules moved to the main package. Run the following from
`formalization/FlatParameters`.

```sh
lake build FlatParameters.MarkedDisplay
lake env lean -j1 ../../experiments/MarkedDistribution/Examples.lean
lake env lean -j1 ../../experiments/MarkedDistribution/Checks.lean
```
