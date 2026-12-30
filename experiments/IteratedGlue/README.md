# Two iterations of gluing

## Experiment

Expanding `GlueLift.Preserves` yields a predicate over all parameter
lines. Its arguments are a section and a proof that the section is local.
The pullback witness applies the original witness to the composite line.
The composition witness feeds the actual projected section and the
resulting proof into the second witness. The formation, pullback and
composition arguments allow arbitrary base universe levels. The families
remain small.

## Integration

For composable maps `f : A → B` and `g : B → C` over `X`, the intermediate
map starts at `B₀ = Glue(A,B,f)`. It projects to the pullback of `B` and
then applies the pullback of `g`. On sections over a point `z` this is
`g (fst z) (fst t)`. The second use of the gluing theorem gives `B₁` over
the square, including the four tests and a proof that the projection
to the twice pulled back family `C` preserves local edges. This uses
`X : U₁`, the four tests for each family, both preservation proofs and the
unary locality input. The tests restrict along any map from a base in
`U₁`. The comparison with an arbitrary family on a triangle needs an
additional transport calculation.

All seven modules passed their pilots and the formal build completed
2,057 jobs. The audit covered 16,191 local declarations, allowing only
`propext`, `Classical.choice` and `Quot.sound`, and checked six proof
dependencies.

## Downstream use

The client uses the universal decoder and its two identity maps. It
derives locality from the detection and descent inputs, applies the
iterated gluing, and restricts along the diagonal. A second test checks
the intermediate map on explicit pairs.
