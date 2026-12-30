# Do the interval tests force the Phoa law?

The nine `TriangulatedModel.Thick*` files form a separate target. Run these
checks from `formalization/TriangulatedModel` with the package toolchain
and dependencies.

```sh
lake build TriangulatedModel.ThickFailure TriangulatedModel.ThickSeparation
lake env lean -j1 ../../experiments/IntervalSite/Checks.lean
lake env lean -j1 ../../experiments/IntervalSite/Examples.lean
```

The audit rejects proof dependencies beyond `propext`, `Classical.choice`
and `Quot.sound`, and checks 15 dependency paths. The examples use both
the ordinary class of functions and the enlarged site.

## Where the extra information lives

`ThickSite` takes the shapes of `TinyInterval.Derived` and enlarges the
arrows. An arrow from P to Q consists of a monotone map on points and
a function on pairs of points. On comparable pairs this function must
act componentwise by the monotone map. This condition is closed under
composition. Arrows out of chains are uniquely determined by their
points. The embedding of the simplex category remains fully faithful.

In `ThickInterval` the values of the representable interval form a bounded
distributive lattice under restriction, with distinct endpoints (the set
level content of A2). In `ThickCounter` the map `spike` on the square
vanishes except at the ordered pair of incomparable points ((0,1),(1,0)).
There its pair value is (1,1). Its two endpoint restrictions vanish.
It violates the upper estimate f(j) ≤ f(1), and no chain sees the failure.
`ThickFailure` exhibits the resulting two distinct maps into the actual
interval exponential with equal evaluations at both endpoints. Both the
interval and the exponential are injectively fibrant.

`ThickSeparation` identifies a missing hypothesis **for these shapes**.
For any class of interval maps containing all standard maps and closed
under restriction along ordinary arrows, separation by vertices is
equivalent to the polynomial formula f(j) = f(0) ∨ (f(1) ∧ j). Detection
by the two endpoints is equivalent to separation by all chain probes.
The proof uses the retraction of each shape from a finite cube. The
ordinary maps satisfy these criteria and the enlarged class fails them.

## Scope of the semantic tests

* `ThickPower` and `ThickDetection` use simplicial presheaves with the
  injective model structure. Flat takes the constant presheaf at the
  point. `flatEndpoints` identifies the flat interval with the two
  endpoints (A4). `discrete_iff` compares the flat counit and the
  constant-function map into the interval power by weak equivalences
  (A5). `separate` tests weak equivalences on all flat cube powers (A6).
  `cylinder`, `tiny` and `tiny_quillen` give the interval exponential
  and its right adjoint, with the Quillen property (A8).
* For A7, `ThickComparison` constructs the subpresheaf of comparable
  values of two interval terms over **any** parameter presheaf. Its
  inclusion restricts to an isomorphism on chains. In `ThickReflection`,
  a strictly local target is one into which restriction along each such
  inclusion is bijective on maps. `stable` proves chainwise invertibility
  for every map inverted by all these targets. The proof uses the
  adjunction between restriction and right Kan extension. `unit_stable`
  tests the raw unit, and `derived_stable` tests the adjoint of any weak
  equivalence on the chain side, including a Reedy fibrant replacement.
* The homotopical test `generated_stable` sends every map left orthogonal
  to the injective fibrations lifting against all comparison inclusions
  to a trivial cofibration on chains. This class includes each comparison
  inclusion and each injective trivial cofibration. `simplex_test`
  extracts the weak equivalence for every simplex.

These statements check specific categorical consequences of the listed
rules. In particular they do not construct a higher inductive localization
on the enlarged site or identify that localization with the right Kan
extension. The internal rules for universes, modalities and their
coherence have not all been interpreted here. This example separates
the tested conditions from the interval law. Full syntactic independence
from the LICS axioms remains open.

## A positive result on the same site

The next eight modules test how much survives after restricting to
comparison-local targets. Run the following from the same package.

```sh
lake build TriangulatedModel.ThickRelative
lake env lean -j1 ../../experiments/IntervalSite/LocalChecks.lean
lake env lean -j1 ../../experiments/IntervalSite/LocalExamples.lean
```

For a shape P, consider the maps P → I given by the principal upsets
of every point of P. There are finitely many. On the locus where they
are pairwise comparable as interval terms, each pair in a substitution
has comparable images. The extra information in an interval term there
is forced by its values on points. `ThickBounds` proves that **any**
vertex equality or inequality holds on this locus. In particular the
Phoa polynomial formula and the two unary bounds hold there.

`ThickFinite` proves by induction that a monomorphism whose image contains
a finite intersection of comparison loci is inverted by every strict
comparison-local target. `ThickSieve` applies this to any pullback of
a sieve containing all the sorted arrows. `ThickLocalized` extends the
argument to internal homs with weak equivalences, using the commutation
of the two precomposition maps and two-out-of-three.

For this test, `ComparisonLocal Z` means that internal precomposition
into Z by every comparison inclusion is a weak equivalence. All right
Kan extensions from simplices satisfy it. `ThickLocalUnary` checks the
inequalities and the polynomial formula against all such Z.
`ThickApplication` identifies every interval function in a represented
context with its code in the exponential. The lemma `witness_iff`
computes the two inequalities via actual evaluation. Given a function F
over the represented shape P, any parameter X → P and any i : X → I,
`local_application` gives a weak equivalence X ⇒ Z to W ⇒ Z,
where W is the subobject of X on which the two inequalities hold.

This is the categorical test suggested by the syntax in
`../GluingCoverage`. It includes every substitution into a represented
context and a fixed target Z. The examples apply the result to the same
`spike` that fails the raw test. No equivalence between this categorical
locality condition and all internally coded simplicial types of a
univalent universe on the enlarged site is claimed.

### Dependent targets

`ThickSections` defines the family of sections for p : E → B and
a : K → B^X as the pullback of E^X → B^X along a. Restriction is an
actual map of these pullbacks. Its composition and identity laws are
proved directly with the two pullback projections.

In `ThickRelative`, `Sections.Local p` tests weak equivalences on these
objects for all comparison inclusions and all a. `Sections.unary`
derives the same conclusion for the inclusion W → X of the unary
bounds in every substituted represented context. Thus restriction
from X to W is a weak equivalence also for the sections of a dependent
target. `Sections.right_local` verifies this hypothesis for every map
obtained by right Kan extension from simplices. The tests involve all
parameters K, with no fibrancy assumption on a particular choice.

## Descent from all simplex probes

The next seven modules prove two descent results with different
notions of locality. Reproduce them in the same package.

```sh
lake build TriangulatedModel.ThickInternal
lake env lean -j1 ../../experiments/IntervalSite/DescentChecks.lean
lake env lean -j1 ../../experiments/IntervalSite/DescentExamples.lean
```

1. `ThickFactor` proves that a substitution satisfies all the principal
   comparisons exactly when it factors through a simplex. The finite
   chain used in the proof contains the point values and both components
   of every pair value. `ThickDescent` identifies sieves containing all
   simplex probes with those containing the sorted locus. This is
   enough for the weak equivalence test on section spaces after any
   substitution into the shape.
2. `ThickPanels` starts with any monomorphism Y → X surjective on every
   simplex in every vertical degree. Pull it back along a map from a
   representable times a constant simplicial set V, with any further
   base change. `panel_sections` proves the section-space weak
   equivalence for any comparison-local family in this context. Here
   V is arbitrary. No global trivialization of the original subobject
   over X is required.
3. For **strict** comparison locality, the extensions in each such
   context are unique. `ThickExtension` proves their naturality and
   `ThickGlobal` glues them using V = X(P) at each shape P. Applying
   this to equalizers shows that chain restriction distinguishes maps
   to a local target. In `ThickCharacterization` this proves that the
   right Kan unit of a strictly local target is monic and then invertible.
4. `comparison_detection` now applies to any map. Its restriction to
   chains is an isomorphism exactly when it induces a bijection on maps
   into every strictly comparison-local target. `ThickInternal` derives
   the corresponding internal-hom isomorphism and the isomorphism on
   parameterized sections for a family whose source and base are both
   strictly local.

For the new gluing argument only a subobject is needed, namely the
region where the unary bounds hold. The unrestricted map theorem in
step 4 concerns strict locality. A global argument with arbitrary maps
and only homotopical comparison locality would require additional
descent for coherent families of extensions.
