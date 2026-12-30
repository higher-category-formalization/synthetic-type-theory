# Restriction of paths between dependent sections

For a map j from A to B and a family T over B, suppose that
restriction of sections along j is an equivalence. Then the
restriction on pointwise paths between any two sections is
an equivalence. `RelativeGluing.pathsTyped` gives a term of
this statement for small families in any object context.

## Experiment

For an arbitrary equivalence with codomain a dependent
product, use equality induction in its fibers. Then descend
the motive along the evaluation map by strong dependent
function extensionality. This retains an arbitrary boundary
homotopy and the entire motive on that homotopy.

## Integration

Apply this induction principle to restriction along j.
For a fixed section f, the type of pairs of a section g and
a path from the restriction of f to that of g is contractible,
where the path is given pointwise. Recognition of identity
systems now identifies this boundary family with paths in
the original section space. Path induction compares the
resulting map with restriction after evaluation. Cancelling
the evaluation equivalence proves the result.

## Downstream checks

The client applies the operation to loops at a dependent
section in a flat context. The audit checks the four main
proofs, including dependence on strong function extensionality,
recognition and cancellation. It excludes calls to the
constant-family induction and restriction theorems. The
formal build passed 557 jobs. The audit covered 5,035
declarations and passed four proof dependency tests.

From `formalization/FlatParameters` run

```sh
lake build FlatParameters.RelativeGluePaths
lake env lean -j1 ../../experiments/RelativePaths/Examples.lean
lake env lean -j1 ../../experiments/RelativePaths/Checks.lean
```
