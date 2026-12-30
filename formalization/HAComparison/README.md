# Decorated operators in Higher Algebra

[FinLifts](../../experiments/FinLifts/) gives two ordinary categories of
operators. Both of their nerves satisfy the
[Higher Algebra definition of an ∞-operad](https://github.com/higher-category-formalization/higher-algebra/blob/7bbeff83d7f138fe259cc343f6b9094cc249d6db/HigherAlgebra/Operad/InfinityOperad.lean).

```lean
import HAComparison

open HigherAlgebra RSTT.HAComparison

example (q : Prop) (A : Type) [AddCommGroup A] :
    Operad.IsInfinityOperad (projection q A) :=
  isOperad q A
```

Each object is a finite list of integer colors. Over a pointed map
each output carries a label in an abelian group A and a color at least
the sum of its incoming colors. At an output with no inputs this lower
bound is zero. The groups and the nerves live in universe zero.

| Projection | Allowed maps | ∞-operad | CoCartesian fibration |
| --- | --- | --- | --- |
| `projection True A` | Every pointed map | Yes | Yes |
| `projection False A` | Inert maps | Yes | No |

## Comparisons

* [Base](HAComparison/Base.lean) sends zero to the basepoint and
  positive indices to ordinary elements. `encode_projection` identifies
  the standard projections with HA's `ρ`. The direction of arrows is
  unchanged. [Lifts](HAComparison/Lifts.lean) proves that the color
  bounds are equalities exactly on coCartesian edges. `marking` compares
  HA inertness with the original marking on every edge.
* [Operads](HAComparison/Operads.lean) proves `isOperad` using HA's nerve
  criterion. For any family of projection lifts, `glue_unique` recovers
  an operator from its composites with the chosen legs.
* In [Operations](HAComparison/Operations.lean), `Operations.comparison`
  identifies HA's `mappingSpaceOver` with the old operation space by
  a simplicial isomorphism. `Operations.comparison_project` identifies
  HA postcomposition with the original component map. For the
  decomposition into unary outputs, `Operations.decomposition_π`
  computes each projection. The index set here is `Fin Y.arity`,
  with `i` corresponding to HA's lifted index `⟨i⟩`.
* [Fibers](HAComparison/Fibers.lean) provides coherent inert transports.
  `fiber_power` gives transports to the unary fiber whose product map is
  a categorical equivalence. `all_transports` proves this for every
  choice. The theorem covers both examples, including arity zero.
  `cocartesian_iff` isolates the extra lift condition.
* [Inclusion](HAComparison/Inclusion.lean) and
  [Labels](HAComparison/Labels.lean) construct HA operad maps by enlarging
  the allowed maps and by applying an additive homomorphism to all
  labels. For any A and B, `exists_operadMap_between_iff` characterizes
  existence from `projection q A` to `projection r B` by `q → r`. It
  leaves the space of all such maps unclassified.

These are comparisons for two families of ordinary nerves. Their
operation spaces are discrete. The comparison neither treats arbitrary
∞-operads nor interprets an internal operad type.

## Build and check

The [manifest](lake-manifest.json) pins Lean dependencies for Lean
4.36.0, including HA `7bbeff83` and its HTT revision `4d9f02a3`.
The latter overrides the HTT revision `93779082` inherited from
FinLifts. This package uses `../../.lake/ha` for external dependencies.
FinLifts and its other local path dependencies still use their own
build directories. To keep those artifacts separate from ordinary
experiment builds, use a dedicated checkout. From the repository root
with the desired revision checked out, run

```sh
git worktree add --detach ../ha-comparison-check HEAD
cd ../ha-comparison-check/formalization/HAComparison
```

Run the following commands from `formalization/HAComparison` in that
checkout. Lake resolves the checked-in manifest. Keep this package as
the Lake root for the [example file](../../experiments/HAComparison/Examples.lean)
as well.

```sh
set -eu
export LEAN_NUM_THREADS=1
lake build
lake env lean -j1 Checks.lean
lake env lean -j1 ../../experiments/HAComparison/Examples.lean
```

If using a single checkout, finish all builds for one pin before
switching to another. Run `lake build` at the new package root before
using `lake env lean` so Lake can rebuild affected path dependencies.

[Checks](Checks.lean) audits local declarations for axioms beyond
`propext`, `Classical.choice` and `Quot.sound`, and checks use of
selected imported results. The [pilot reviews](../../experiments/HAComparison/)
describe the three comparisons and the concrete binary test.
