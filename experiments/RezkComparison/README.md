# Rezk types and completeness

This experiment compares the finite inverse diagram of [Riehl–Shulman v5](https://arxiv.org/pdf/1705.07442v5#page=75)
with HCFP's coherent isomorphism test. It also treats [§10.10](https://arxiv.org/pdf/1705.07442v5#page=52)
in the object theory and in the Reedy geometry. The Lean namespace is
`RSTT.RezkComparison`. The project inherits the pinned toolchain and HCFP
dependencies via the local ReedyModel package.

## Geometry

Write `R(i,W)` for restriction between horizontal weighted limits and
`P(i,W)` for the actual bisimplicial exponential map
`(MonoidalClosed.pre (verticallyDiscrete.map i)).app W`.

- `Weight.E` attaches two triangles to an edge using the first and last
  outer horns. The 01 face of the first triangle and the 12 face of the
  second are that edge. Each 02 face collapses to the appropriate vertex.
  The two remaining short edges are independent. The two pushout
  conditions and uniqueness are available as `Weight.glue`,
  `Weight.squareL`, `Weight.squareR` and `Weight.ext`.
- `Weight.iff_extension` says that an edge in a quasicategory extends to
  this diagram precisely when it has inverse data. The converse uses
  the homotopy category to identify the two inverse classes.
  For an inner fibration over a quasicategory, `Weight.lift_iff` identifies
  the right lifting tests against the finite source vertex and the
  coherent source vertex. A lift of the equivalence edge allows the
  two outer horns to be filled over the prescribed triangles.
- `a24` applies this result to the vertical restrictions of any Segal
  space. It gives the equivalence between HCFP `IsRezkComplete W` and
  the trivial Kan fibration test on `R(Weight.source,W)`.
- `finite_source` gives the equivalent Reedy trivial fibration test on
  `P(Weight.source,W)`, RS A.25–26. `Ambient.criterion` checks arbitrary
  horizontal and vertical monomorphisms. The proof uses HCFP's
  isofibration theorem for Leibniz cotensors and Reedy's `corner_test`.
  The reverse implication specializes to the initial map to the tensor
  unit. `a25` combines this with A.21, giving a single equivalence
  with `IsCompleteSegalSpaceSpec W` for arbitrary bisimplicial sets.

For a Reedy fibrant `W`, `Groupoidal.theorem1010` proves

```lean
Groupoidal.DiscreteTest W ↔
  IsCompleteSegalSpaceSpec W ∧ IsGroupoid (rowZero.obj W).HomotopyCategory
```

Here `DiscreteTest` means that `P(Δ[0] → Δ[1],W)` at the **source**
is a Reedy trivial fibration. This allows arbitrary higher homotopy.
The proof uses left-horn cancellation for the Segal condition. Transposing
at the empty boundary of the point gives a left fibration over a terminal
object, hence a Kan zero row. Conversely, groupoidality makes the zero
row Kan. Restriction to the first vertex makes all horizontal columns
Kan by Reedy fibrancy. Lifting the inverse triangles against each vertical
boundary proves the trivial Kan fibration test on `R(Weight.edge,W)`.
This extends invertibility to arbitrary vertical weights. Repeating
the lifting argument with Leibniz cotensors proves the corresponding
ambient edge test. Cancellation against A.25 gives the endpoint test.

## Internal type theory

All terms in `Internal` are in the open deep embedding. The Segal witness
`c` selects composition. The left and right factors of `bi A c x y f`
are homotopy fibers of precomposition and postcomposition at the two
identity arrows. Application computes to the selected composite by
the ordinary Π β rule.

- `common` and `Common.witness` implement 10.1. The path between the
  independently supplied inverse arrows uses the two unit paths,
  whiskering and the associator.
- `theorem102` contracts the type of inverse data given an inhabitant.
  `Common.preInverse` and `postInverse` use the explicit local ordinary
  `WeakFunext` scheme to convert pointwise homotopies to function paths.
- `isos`, `identityIso`, `idtoisoTyped` and `idtoisoBeta` implement
  (10.5) by based path induction. The base is explicit and can be
  specialized to the chosen identity. `complete A c` expresses
  contractibility of the total isomorphism family at each source.
  `idtoisoEquiv` and `basedOfIdtoiso` prove the two implications
  relating this formulation to 10.6. The converse takes the equivalence
  in every ordinary substitution instance with the base reindexed.
  `rezk A` packages a Segal witness with completeness.
- `Internal.forward` derives `groupoidal A` from `isDiscrete A`, with
  the weak scheme above and the same relative funext assumption as
  Foundation's discrete-to-Segal theorem. The inverse data extend from
  the identity along the contractible total space of outgoing arrows.
  Proposition 10.2 and a dependent triple contraction then give
  completeness. `Internal.backward` uses a judgmental retract to forget
  the last coordinate, with no extensionality hypothesis. The two
  fields of `groupoidal` share a single Segal witness.

## Scope and verification

The two proofs here are independent. The downstream package
[RezkGeometry](../../formalization/RezkGeometry/) transfers the
object-language proof. RS 5.12 replaces paths to composites with
boundary triangles in the two inverse families. After that change
of presentation the comparison identifies both geometric projections.
All tests use the source vertex. No explicit equivalence of simplicial
sets between the finite weight and the coherent interval is required.

Run `lake build` and `lake env lean Checks.lean` here. The second command
audits declarations by module, allowing only Lean's standard
`propext`, `Classical.choice` and `Quot.sound`. It also checks paths
through proof bodies to the finite horn lifts, geometric comparisons,
internal path operations and contraction results.

The canonical Lean sources for RezkComparison now live in [formalization/RezkComparison](../../formalization/RezkComparison). This experiment builds those same modules and retains its own checks.
