# Rezk types and completeness

This library compares the finite inverse diagram of [Riehl–Shulman v5](https://arxiv.org/pdf/1705.07442v5#page=75)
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
- `theorem103` and `theorem104` give object-language equivalences
  from inverse data and from isomorphisms of transformations to the
  corresponding families at each argument. The `IsoData` result includes
  both maps and inverse paths. Its `equiv` method returns the term
  witnessing contractibility of every fiber. Evaluation and assembly
  use 6.3 and 6.5. The underlying arrow equations in `giveIso` and
  `takeIso` are judgmental.
- `isos`, `identityIso`, `idtoisoTyped` and `idtoisoBeta` implement
  (10.5) by based path induction. The base is explicit and can be
  specialized to the chosen identity. `complete A c` expresses
  contractibility of the total isomorphism family at each source.
  `idtoisoEquiv` and `basedOfIdtoiso` prove the two implications
  relating this formulation to 10.6. The converse takes the equivalence
  in every ordinary substitution instance with the base reindexed.
  `rezk A` packages a Segal witness with completeness.
- [Transport](RezkComparison/Transport.lean) derives 10.7 by based path
  induction with both the target and the path variable in the motive.
  `theorem107` compares the action of the selected covariant lift along
  the first field of `idtoiso` with ordinary transport. At reflexivity
  the action computes propositionally by the covariant unit law.
- [FunctorIso](RezkComparison/FunctorIso.lean) derives 10.8 on arrows
  by the same induction. `mapIso` sends a common inverse and both of its
  paths through the functor. `theorem108Edge` uses no extensionality.
  `theorem108` compares the full pairs by invoking 10.2 with ordinary
  weak funext for the inverse data over the target arrow.
- `theorem109` proves that functions into a Rezk type form a Rezk
  type by realizing the total based isomorphism family as a homotopy
  retract of a product of contractible families. Applying
  `idtoisoEquiv` to its completeness field gives the equivalence of
  the path-induction map. The three results for ordinary exponents
  use local ordinary weak funext. `Internal.Shapes` supplies all three
  results for shape exponents, using relative funext for the empty
  inclusion. For 10.3 and 10.4 ordinary weak funext is also used over
  the shape. See the [six applications](../../experiments/RezkSection/Examples.lean).
- `Internal.forward` derives `groupoidal A` from `isDiscrete A`, with
  the weak scheme above and the same relative funext assumption as
  Foundation's discrete-to-Segal theorem. The inverse data extend from
  the identity along the contractible total space of outgoing arrows.
  Proposition 10.2 and a dependent triple contraction then give
  completeness. `Internal.backward` uses a judgmental retract to forget
  the last coordinate, with no extensionality hypothesis. The two
  fields of `groupoidal` share a single Segal witness.
- [Represented](RezkComparison/Represented.lean) derives 10.11.
  `theorem1011` gives inverse data for the image of the identity.
  `Represented.atPair` needs equivalences only at the two representing
  objects, provided the map is a term over the whole base.
  [RepresentedData](RezkComparison/RepresentedData.lean) takes a single
  dependent product of equivalences. `Represented.result` uses the §9
  evaluation map and `Represented.identify` yields a path from the
  second representing object to the first in a Rezk type. Both proofs
  are independent of extensionality. See the [client tests](../../experiments/RezkTransport/).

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
