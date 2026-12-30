# Varying groupoids on finite pointed sets

Run `lake build` and `lake env lean Checks.lean` here. Import `FinGeometry` and
open `RSTT.ClassifyingDiagram.FinGeometry` for the application. The two
submodules apply to arbitrary small bases. This package uses the
[classifying diagram](../ClassifyingDiagram/README.md),
[HigherFin](../HigherFin/README.md) and the integrated
[relative Yoneda theorem](../../formalization/RelativeYoneda/README.md).

For an abelian group A the fiber at a finite pointed set S is the
nerve of the one-object groupoid with automorphism group
$A^{S\setminus\{*\}}$. On the skeleton this is $B(A^n)$. A pointed
map sends a loop label to the sum of the labels in each non-basepoint
fiber. At arity two the transposition exchanges labels and the fold
adds them. These calculations determine actual maps of fibers of a
Reedy left fibration. They supply an example in which transport can
act nontrivially on loops.

## From a diagram of groupoids to a left fibration

[FinGeometry/Fibers.lean](FinGeometry/Fibers.lean) proves three steps.

1. `coherent_left` sends a left fibration of simplicial sets over a
   quasicategory to a Reedy left fibration of coherent nerves. The
   proof identifies the relative horizontal restriction arrow with
   the image of an internal hom comparison under the ordinal groupoid
   singular functor. The initial vertex inclusions are left anodyne.
   HCFP supplies the lifting tests and the left fibration theorem for
   the nerve of the Grothendieck projection.
2. For any small C and F from C to small groupoids, `groupoids` applies
   this result to the classifying diagram of the projection from the
   Grothendieck construction of F. Over c, `Groups.identify` gives an
   isomorphism of simplicial sets between the strict fiber in the object
   space and the nerve of F(c). To see this, a diagram over the constant
   diagram at c factors uniquely through the inclusion of F(c). Apply
   this at every vertical grid and then restrict a groupoid grid to a
   string of arrows via `Higher.zeroIso`.
3. `Groups.yoneda` gives lifting against **all** monomorphisms for the
   composite of HCFP's covariant Yoneda evaluation with this isomorphism.
   The source is the vertical mapping space from the join representable
   at c into the projection, over the classifying diagram of C. This
   uses the transferred weak equivalence in `Native.yonedaWeak` through
   `RelativeYoneda.join`. A section of evaluation carries a nontrivial
   loop into the mapping space by `Groups.mappingLoop`.

[FinGeometry/Lift.lean](FinGeometry/Lift.lean) computes transport. For
each arrow f from c to d, `Groups.transport` is a map from the nerve of
F(c) to the horizontal edge space of the total diagram. Whisker the
canonical natural transformation in the Grothendieck construction by
an arbitrary vertical grid and uncurry. The comparison is natural in
the vertical simplex. `Groups.over_edge` identifies the base edge in
every degree. `Groups.starts` and `Groups.ends` compute both endpoints
using the strict fiber inclusions. The target is the nerve of F(f)
followed by the inclusion at d.

## The calculation on the skeleton

[FinGeometry.lean](FinGeometry.lean) takes the existing `Pointed.Size`
and `Based` with all pointed functions. The concrete coefficient group
has type `Type 0`.

- `factor` writes every map as an inert discard followed by an active
  map by enumerating the surviving inputs. Inert means exactly one
  preimage for each non-basepoint output. Active means only the
  basepoint goes to the basepoint. `inert_iff` and `active_iff` prove both
  characterizations by unique diagonal fillers in ordinary squares.
- `push_id`, `push_seq` and `push_add` give a groupoid-valued functor
  `coefficients A`. Summation includes empty preimages and ignores
  labels sent to the basepoint. `left`, `evaluation`, `transport` and
  `loop_action` specialize the geometric constructions to this example.
- `inert_action` selects each output from its unique input. The inert
  projections induce the additive equivalence `coordinates` at every
  arity, including zero. The binary fold is active and acts by addition.
- Take A = ℤ/2 at arity two. `moved` detects the exchange of (1,0) and
  (0,1). The automorphism group is abelian, so conjugating cannot
  undo this exchange. `noNaturalOnHo` rules out a natural transformation
  from the induced endofunctor of the homotopy category of the nerve
  to its identity. `loop` detects a nonidentity endomorphism in the
  homotopy category of the corresponding Yoneda mapping space.

The earlier [product example](../HigherFin/README.md) kept a fixed
groupoid factor. Here the group and its functorial action both vary.
The example still uses groupoids, so it tests 1-types. The higher
homotopy groups of general space-valued diagrams remain outside this
calculation. The factorization proof concerns the ordinary skeleton.
An operadic application would need comparison with marked inert edges
and the cocartesian and mapping-space conditions of an ∞-operad.
The chosen lifts above compute the action on each arrow. Comparing
them with a full straightening construction or a synthetic §8 choice
of lifts is a further question.

`Checks.lean` scans all declarations of the package for axioms beyond
`propext`, `Classical.choice` and `Quot.sound`. It also follows proof bodies,
including opaque declarations, to check selected dependencies.
