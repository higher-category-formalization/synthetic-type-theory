# Testing the tiny interval

Two pilots were checked here before promotion to
[the library](../../formalization/TinyInterval/README.md). These tests
now import the promoted declarations.

1. The explicit interval adjunctions allowed a small implementation
   independent of Kan extension infrastructure. The restriction maps
   and the two transposes are executable. [TinyIntervalPilot](TinyIntervalPilot.lean)
   evaluates a strict test on the constant false and constant true
   families. It also separates the two coordinates of a square. Neither
   triangle contains its generic element, so an ambient comparability
   rule would be unsound.
2. A test at all generalized elements can encode an operation natural
   in its inputs when the local answers are unique. The pilot led to
   separating the unconditional classification of local data from the
   geometry needed for the global conclusion. [ClassifierPilot](ClassifierPilot.lean)
   extracts a single choice of local lifts over any test object from
   a map to the strict category classifier.

## A family that separates S and Cat

[WalkingPilot](WalkingPilot.lean) uses one code over the terminal
presheaf. Its decoding is the representable interval. The test on
individual fibers accepts this one code. Inner filling is proved by
constructing the monotone two-simplex pointwise. Local lifts over
the point have to be constant. Compare a putative lift with the
constant edge at its source, then use monotonicity on the remaining
side of the triangle. Constant edges pass the unrestricted outer
horn test for every base and every parameter. This discharges both
fields of the strict geometry record for this example.

Consequently this family factors through the strict category
classifier. It fails the space test already over the terminal base.
The constant false edge and the generic edge start at the same
point and give distinct lifts. Monotonicity excludes a reverse edge.
This example checks the horn and lifting predicates directly. It
assumes a trivial fiber filter, so it does not prove that the
interval has the homotopical Rezk property.

Run `lake build` and `lake env lean Checks.lean` here. The dependency
on the Lean standard library package in `formalization/` is local.

## Stage 1. Which data survive transposition?

Fix an ordinary code family A on X. For a subobject K of X prescribe
an actual witness over its restriction. The test on the powered universe
is a subpresheaf φ. Its witnesses live in a display q over the accepted
codes. The lifting hypothesis on q asks for extensions against all
monomorphisms of the chosen parameter sizes.

[Relative](../../formalization/TinyInterval/TinyInterval/Relative.lean)
first transports an entire square through the adjunction. The left map
becomes the finite power of the original mono, still a mono by evaluation
on extended cells. The two naturality laws preserve both sides of the
square. Hence the iterated right adjoint preserves the lifting hypothesis.
Cancellation for the iterated right adjoint of the inclusion of φ compares
the restriction of the accepted name with the one on K. Only then do we
extend the supplied witness. This gives `Test.coverage` for every finite
power, including zero.

**Review.** The name has to agree on K. Its uniqueness accounts for that
agreement. Extending the witness uses the separate hypothesis on q. The
result parallels [coverage in the Reedy model](../../formalization/SpaceFamilies/SpaceFamilies/Coverage.lean)
at the level of the argument. The two sites and their notions of code
remain distinct. The test does not produce a univalent universe or an
interpretation of the flat binders in the tiny interval axiom.

## Stage 2. Can the ends of a witness disagree?

[Labels](../../formalization/TinyInterval/TinyInterval/Labels.lean)
assigns a label to each pair of a cube vertex and a simplex vertex.
A line amounts to its two endpoint labelings. A map into the label
object can be extended along any mono by retaining labels on the
old vertices and using a default label elsewhere. This gives a lift
against the source projection by extending the target labels.
Pulling the projection back over the zero subobject in the powered
interval fixes the source at false.

[BoundaryPilot](BoundaryPilot.lean) prescribes false and true as
targets at the two vertices of the vertical simplex Δ[1].
`Boundary.different` extends both at once and reads them back through
the inverse transpose. `Boundary.distinct` distinguishes the transposed
witnesses over the same point and the same ordinary name. Keeping just
the first witness and varying the name along the horizontal identity
interval fails the test at true, as `Boundary.obstruction` shows.

**Review.** Requiring a unique strict lift would exclude the positive
example. An unqualified extension rule would accept the negative one.
The proof uses the source projection of an explicit presheaf. For
local cocartesian choices in a homotopical model, constructing a witness
display satisfying this lifting hypothesis is still an open step.

## Stage 3. When do local lifts become universal?

[Ordered](../../formalization/TinyInterval/TinyInterval/Ordered.lean)
uses cubical nerves of posets. A generalized edge is a monotone map
on a cube with one extra coordinate. The outer filler with bottom
and diagonal given exists exactly when the bottom target lies below
the diagonal target at each parameter vertex. This gives uniqueness
of local lifts by antisymmetry. For an arbitrary base triangle, vary
the requests in the square of `Selected.square`. The corners 00 and
10 give the lifts of 01 and 02. Monotonicity compares their endpoints.
Locality of the second compares with every competing diagonal. The
resulting inequality constructs the unrestricted outer filler.
The order also gives the relative inner fillers.

[DiamondPilot](DiamondPilot.lean) sends the diamond with bottom z,
incomparable u and v and top t to the chain 0, 1, 2. Their images
are respectively 0, 1, 2, 2. For each starting vertex and admissible
base edge there is a least possible endpoint. The corresponding edge
passes the full local test under further substitutions. But the lifts
out of z towards 1 and 2 end at u and v. A coherent selection would
give an outer triangle with side u ≤ v. Thus even with no additional
fiber restriction the identity name cannot factor through Cat.

**Review.** This discharges both fields of `Geometry` for every map
between these nerves, for arbitrary parameter presheaves. The diamond
detects replacing generalized requests by requests at external vertices.
The fiber predicate remains an input. Comparing these strict fillers
with dependent homotopy fibers for general categories is a further
problem. The [audit](Checks.lean) checks the proof dependencies of the
classification, the two tests and the finite transposition argument.

## Reflection review 1. From chains to a universal map

A cube of the first construction consists of a matching family on
the arrows into that cube which factor through a linearly ordered
retract. This is a sieve, and every member factors as a composite of
two members by idempotence. This factorization is enough to detect
equality of matching families by restriction. When the input is
separated, the matching families satisfy unique gluing. We therefore
used two applications in [L](../../formalization/TinyInterval/TinyInterval/Reflection.lean).
The proof of the universal map uses unique gluing in the target.
It only requires the target to be local, with no size relation
between input and target.

## Reflection review 2. Is the test the interval test?

An abstract reflection at the chain sieve would say little about
the desired interval comparisons without a second theorem. First
we produced a monotone projection onto each finite chain image,
recursively comparing the two faces of a cube. The simplex coordinate
can remain the identity. Next we used stability under substitution
to iterate gluing along the comparison cover for two coordinates.
On a fixed cube the list of pairs of axes is finite. A substitution
whose restrictions of these axes are pairwise comparable has linearly
ordered image. Conversely every pair of monotone Boolean coordinates
becomes comparable on a chain. This gives the equivalence
[simplicial_iff](../../formalization/TinyInterval/TinyInterval/ComparisonCover.lean)
for every strict presheaf.

## Reflection review 3. What changes after reflection?

For an ordered nerve, vertices recover a cube and one-dimensional
chains certify monotonicity. Testing the labeling presheaf additionally
checks variation in the vertical degree. The square itself is already
local, but the [subpresheaf of its chain probes](ReflectionPilot.lean)
is not. The two incomparable vertices prevent its generic square
from belonging to it. Reflecting this subpresheaf recovers the whole
square. The proof exhibits both inverse maps and an element missed
by the unit. The comparison for pullbacks projects and pairs the
matching families themselves. This checks left exactness without
substituting a homotopy pullback or assuming that every display of
witnesses is local.

Run `lake build` and `lake env lean -j1 Checks.lean` here and in
[the library](../../formalization/TinyInterval/).
