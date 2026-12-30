# The classifier of spaces and the HCFP category of spaces

Let C denote the zero row of the complete Segal space of codes for
small Reedy left fibrations. Let S denote the simplicial nerve of the
simplicial category of small Kan complexes, in the HCFP presentation.
Both live at level u+1 and classify spaces at level u.

Import `SpaceBridge` and open `RSTT.Simplicial.SpaceBridge`.

## Stage 1 · families and size

* **Row** proves that the zero row of every Reedy left fibration is a
  left fibration. It uses the zero-boundary lifting test and needs no
  fibrancy hypothesis on the base.
* **Size, Nerve, Encode** use the coherent nerve to present HCFP's
  pointed projection as a small Reedy left fibration. Classification
  followed by restriction defines E = encodeSpaces, from S to C.
  The square with encodePoints is a pullback. For every diagram a in S,
  encodeAt a is an isomorphism of the two actual pullbacks.
* **Fibers, Decode** straighten the row of the generic family. Proving
  smallness of each fiber from its slots and using the essentially small
  full subcategory gives D = decodeSpaces, from C to S. The comparison
  with the large straightening is a single equivalence of diagrams.
* **Compare, Family** turn the classification zigzag into a single
  map over C. Its pullback along every simplicial map is a geometric
  weak equivalence. Use genericFamilyAt for an arbitrary family of
  codes and represented_weak for the comparison from the universe
  lift of any small Kan complex to the fiber of its name.

**Review.** The two directions have different strengths. Encoding gives
an actual pullback. Decoding gives a universally weakly equivalent
family. This suffices to compare names in S by uniqueness of
straightening and proves encode_decode. It leaves the problem of
reflecting this comparison back into C, where the original univalence
theorem requires a levelwise equivalence of bisimplicial families.

## Stage 2 · comparing names over parameters

* **Extension, Stages** lift along the vertically discrete counit and
  detect levelwise equivalences by comparing the axes of each fiber.
  First-vertex restriction propagates the result to every horizontal
  degree.
* **Faithful, Equivalence** lift the map of rows to the entire family,
  use ordinary univalence for the original codes, then turn a vertical
  homotopy into equivalence on the horizontal row. The result
  diagramUnique works over every simplicial parameter. This gives
  decode_encode, hence spacesEquivalence on the actual functor D.

**Review.** The equivalence of categories and comparison of families
are separate public results. This argument uses no internal universe
syntax. Its next test is to identify the image of a chosen transport
in the actual pointed projection and apply classification to families
depending on both arguments of Hom.

Run `lake build` and `lake env lean -j1 Checks.lean` here. The audit
checks the axioms of all local declarations and follows the proof
dependencies of the main comparisons.

## Action on arrows

For an arbitrary simplicial parameter K, a family of arrows and a
family of elements in the source, Transport.probe supplies input to
the existing directed-univalence map. Transport.Probe.act applies that
actual map. The path witnessing its transport starts at the input and
ends strictly at the output. The definition uses no external evaluation.

The theorem mapping proves the homotopy equivalence on right mapping
spaces. For a K-family there, runs gives a probe. For **every** such
probe, inducedEvaluation identifies the evaluation of the induced map
with its action after decodePoints, up to homotopy **in the target
fiber**. The comparison of prisms uses the join extension defining the
induced map. Conversely, Transport.encoded and Transport.evaluation
use the pullback to test any HCFP overcategory family with a point at
its source. This distinguishes equivalence of mapping spaces from the
calculation of what the map does.
