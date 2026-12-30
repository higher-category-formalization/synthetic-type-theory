# Space families in the Reedy model

## Stage 1. Which parameters and which witnesses?

The first prototype is now [SpaceFamilies](../../formalization/SpaceFamilies).
It tried the stronger relative lifting problem on the entire parameter
presheaf before passing to vertical mapping spaces. The code b, a map
into Spaces, can vary throughout the parameter. Prescribed covariance
proofs on a subobject must extend without changing b. The proof can
retain the center and all contracting paths. It works by pulling back
the universal low-face test and applying closure of trivial displays.

The resulting `classifier_trivial` uses the native HCFP simplicial
mapping space. Evaluating in horizontal degree zero is justified by
the vertical parameter adjunction. `Power.comparison` uses actual
evaluation with both axes of X varying. This avoids assuming fibrancy
of a product with an arbitrary simplicial parameter.

**Assessment.** A pointwise existence test would forget required
boundary data. A test only along X does not detect directions in a
general horizontal parameter. Keep the classifier over all left
codes and the relative witness over X separate. For an arbitrary
ordinary code, the factorization criterion on probes checks the whole
product. For a single code over a Reedy fibrant X, `factor_syntax`
checks the actual open interpretation. The next test must read the
lift selected by the supplied witness and compare its endpoint with
the transport term.

## Stage 2. Does the comparison see the supplied proof?

The endpoint of a fresh uniform lifting choice need not describe the
choice in a user-supplied witness. The [second test](../../formalization/SpaceFamilies/SpaceFamilies/Centers.lean)
uses `applyAt` and `Paths.external` on that witness. It checks strict
naturality of the resulting center by Π-η, substitution for λ and Π-β,
then compares the lift with both the uniform (A.29) choice and
the interpretation of the open §8 transport term. The relative path
comparison uses triviality of the path endpoint display of (A.29).

**Assessment.** The supplied witnesses determine actual natural choices.
Different choices are compared over the same base line and initial point.
There is no inference of equality of sections from contractibility.
The argument depends on the left-fibration test for *all* lifts. For
category-valued coefficients a further condition singles out the locally
cocartesian ones.
## Stage 3. How far do the two generalizations go?

**Category-valued families.** Applied to the row of a decoded family, the
coherent choice criterion from [Cocartesian](../../formalization/Cocartesian/)
gives a simultaneous choice of local lifts. The extra condition that
separates left fibrations among inner fibrations with this choice is
Kan fibrancy of all vertex fibers. The criterion is expressed in the
Cartesian orientation of the local lifting API. For the decoded family
we also check the ordinary strict fibers before taking opposites.
The supplied center gives an actual prism over the given family of
arrows in the classifier. Its first endpoint, projection and last
endpoint are computed, and every resulting marked edge is
cocartesian. This uses the left-fibration property of the entire
generic projection. Replacing all lifts by locally cocartesian lifts in
the varying witness construction still needs a relative display with
contractible fibers. The coherent choice criterion alone gives no
such display in the Reedy model.

**Triangulated type theory.** The obstruction `NotTiny.no_transpose`
asks for less than the strict adjunction of
[TinyInterval](../../formalization/TinyInterval/). Take the vertically
discrete simplicial presheaf of arbitrary predicates on edges.
Two maps from the interval power of the square agree after pulling
back to every chain. One detects both incomparable corners and the
other is always false. They disagree on the identity square.
Naturality on chains forces equal transposes on every cell, contradicting
injectivity. This rules out a strict representing object in the
simplicial presheaf category, even in a larger universe. It leaves
the cubical construction and questions of homotopy-coherent
representation separate. In particular the Reedy proof of the first
two stages does not presuppose the tiny-interval adjunction.

## Reproduction

From [formalization/SpaceFamilies](../../formalization/SpaceFamilies/),
run `lake build`, then
`lake env lean -j1 ../../experiments/SpaceFamilies/Boundary.lean`.
The example extends a compatible boundary over Δ[n], retaining the
input family in HCFP's evaluation convention. The library sources
contain the prototypes after review.
