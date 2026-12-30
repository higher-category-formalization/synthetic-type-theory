# Reflection of equivalences by a total map

For a fixed base X in U₀ or U₁, let A and B be small families and
let α map A into B over X. The term accepts an invertibility proof
for the actual total action sending (x, a) to (x, α(x)(a)).
It derives invertibility of α(x) at every x.

## Experiment

Decode a point of the total fiber over (x, b) into a point of
the fiber of α(x) at b. Induct on the path in the total codomain
with motive the fiber over the moving pair. This computes to the
canonical point at reflexivity. The motive is small even when the
space of indices is large.

## Integration

Apply the decoder to the chosen center in each total fiber.
The contraction of the total fiber supplies a path to every
canonical graph point. Applying the decoder gives the required
path in the small fiber. A second path induction and dependent
pair elimination turn these paths into contractions on all fibers.
The proof does not require uniqueness of paths in the base.

For a base available under a flat lock, apply the resulting
pointwise proof at the underlying point of every flat parameter.
Both the premise and the component maps retain their original
types. The rule permits arbitrary ambient parameters for A, B
and the family of maps.

## Downstream checks

The client expands the total action, then specializes the flat
restriction to the interval and to the universe of small types.
The build passed 167 jobs. The audit checked 2,252 declarations
and four proof dependencies.

From `formalization/FlatParameters` run

```sh
lake build FlatParameters.TotalReflectionFlat
lake env lean -j1 ../../experiments/TotalReflection/Examples.lean
lake env lean -j1 ../../experiments/TotalReflection/Checks.lean
```
