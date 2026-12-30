# A local interval test for the gluing horn

Run these commands from `formalization/FlatParameters`.

```sh
lake build FlatParameters.GluingDenseInner
lake env lean -j1 ../../experiments/GluingCoverage/Checks.lean
lake env lean -j1 ../../experiments/GluingCoverage/Examples.lean
```

The six modules use the same raw syntax, dependent restriction map and
proof checker as the original gluing argument. The audit checks the
dependency paths to the new terms and rejects reliance on the old
`unary`, `cutSquareTyped` and `pointInner`.

For each f : I → I and i : I, write W for the pair of inequalities
f(1) ∧ i ≤ f(i) ≤ f(1). In `GluingHorn.LocalCut.localUnary` the test
is that D → (W → D) by constant functions is an equivalence for every
small simplicial D. It asks for this separately at each f and i.
`LocalCut.innerTyped` derives the original `innerCut` from this test.
`Directed.localPointInner` then proves the inner condition for the
gluing family over (C → Cat) × I for every category code.

## Why the pointwise test suffices

1. `GluingLocalCut` compares restriction by Q and R when they imply
   one another under a test W. Locality of D at W extends functions
   from the two predicates. The resulting maps exhibit a retraction
   when the receiving predicate is a proposition. The retraction on
   dependent sections commutes with restriction to the face.
2. `GluingDenseCover` replaces Q by K ∨ (Q ∧ W), where K is independent
   of the point. Under W, the two predicates agree if K implies Q
   there. On a second test C, suppose Q ∧ W implies K or the face.
   The replacement then has the required global-or-face cover because
   K implies the replacement at every point. `GluingDenseCut` combines
   this with the original cut lemma and the retraction.
3. `GluingDenseBounds` takes Q to be f(t) = 0 and K to be e = 0, with
   e the value at the top corner. W is the pair of bounds at that
   point, and C compares e with the ordinate. The upper bound yields
   K → Q. The lower bound and C yield K or the bottom face under Q.
4. `GluingDenseSquare` substitutes j ↦ (x ∨ j,j) in the unary locality
   test and transports both endpoint values when y ≤ x. Finally
   `GluingDenseInner` specializes to the actual simplex and interval,
   then applies the decoding and gluing arguments.

The local test is an explicit premise. This derivation does not by
itself supply that premise from the LICS rules. The independence tests
for the enlarged site have their own target in `../IntervalSite`.
