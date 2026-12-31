# Preservation on the interval in Corollary 38

## Constant fibers

`Preserved38Frame` starts with a selected lift on a constant source.
Its stationarity and its specified initial path identify the lift with
the constant section. Transport the marking across that equality.
A preserving map sends this section to a marked section of the
constant target. Stationarity there gives equality at arbitrary
parameters. Two uses of function extensionality give constancy of
the map itself. The pilot confirmed that no additional lattice law
is needed in this step.

## Varying endpoints

For a line of arrows with fixed endpoints a and b, the actual source
and target functions u and v come with paths p(j) from u(j) to a and
r(j) from v(j) to b. A direct proof of contractibility by collecting
the sections exhausted the kernel memory budget in the pilot.
`Preserved38Induction` instead uses the already verified mixed
homotopy induction of `HomLocality`. It contracts each pair of a
function and its homotopy to a fixed function. This gives induction
with motives in U₀ and U₁. The larger motive quantifies over the
second moving endpoint. `Preserved38Moving` then compares the actual
two transports used by `Fiber38.move`, first in the source and then
in the target.

The scripts through `Preserved38Fiber` passed the pilot. Instantiation
at the interval, open substitution and the specialization to Cat were
checked against the same action on the syntax. `Preserved38.compare`
uses Segal and Rezk properties of the decoded fibers, the source
selection, and a preservation witness for the family of maps.

## The actual action on edges

Apply the forward cylinder construction to the identity family over
the type of all edges of Cat. Transport its record data along the
pointwise comparison with `Edge38.read`. This yields a preservation
witness that can be reindexed to a line with a small parameter. The
three computations in `Preserved38Read` identify its source, target
and map with those in the moving-endpoint calculation.

`Preserved38.images` proves the image comparison without a Segal
hypothesis on Cat or an embedding premise. The last example uses
the embedding of the record map to reflect that comparison and
obtain interval locality of the actual hom type. The two steps are
audited separately.

Run from `formalization/FlatParameters`.

```sh
lake build FlatParameters.Preserved38Images
lake env lean ../../experiments/Preserved38/Examples.lean
```
