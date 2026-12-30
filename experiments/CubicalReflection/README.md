# Review of cubical reflection and the family test

The client imports [CubicalReflection](../../formalization/CubicalReflection).
For the argument and the scope of the underlying comparison, see the
[formal package notes](../../formalization/CubicalReflection/README.md).

## 1. Experiment

The initial experiment tested restriction to the simplex category,
right extension and powers on diagrams of simplicial sets. The first
obstacle was the difference between a verified lift over every object
and one lift compatible with all substitutions. The old
[diamond test](../TinyInterval/DiamondPilot.lean) detects exactly this
difference for ordered families.

The first three displays tested Rezk completeness at a constant
equivalence, an inner horn on a triangle in a square, and vertical
arrow requests with an additional space of global choices. That last
test recognized whether the *entire* family was cocartesian in any
pointed context. A map into a passing part of a failing base requires a
different test.

The revised experiment formed a dependent product over the requested
endpoint of each arrow. It retained arbitrary horizontal arrow
parameters. The pullback of the projection over a family of arrows admits
a section precisely for cocartesian changes of base. The proof of
extension uses the geometric lift comparison on just these parameters.
This is the version that transfers to the locus of accepted names.

## 2. Integration

The definitions were compiled in the pilot and then promoted into
`formalization/CubicalReflection`. The pilot sources were replaced by
this public client to avoid testing a second copy. The packages use
the same HCFP dependency graph as `HornLifts`.

The final change of model has two stages. First, the interval right
adjoint detects trivial fibrations by evaluating constant lines at zero.
Second, the column calculation identifies the actual horizontal power
of the extended nerve with the extended nerve of the arrow object.
This makes the section of `Selection.project` a relative transpose
via `Tiny.witness 1`. No global choices are supplied to that projection.
The proof dependency checks enforce this distinction from the first
experiment. The formal audit covered 796 declarations and ten
dependency checks.

## 3. Independent use

[CubicalPilot](CubicalPilot.lean) uses the inclusion of the initial
vertex into the walking arrow. Both relative Rezk and inner horn tests
pass. The identity of the base fails to factor through the locus, since
no edge over the walking arrow can begin at the unique point upstairs.
Pullback to the initial vertex succeeds by monicity. On this same
family the client establishes the following consequences.

* The positive name admits a transposed section and relative extensions
  keeping prescribed restrictions.
* The negative name admits neither a section nor the relative extension
  property.
* Restricting to the generic passing part retains the Rezk and horn
  tests and gives simultaneous local choices.

For the existing universal family, reading a represented name on the
zero row recovers the given functor. Every reindexing of the associated
family passes the dependent selector. The identity example above
checks that this conclusion genuinely uses the chosen family.

Run `lake build` followed by `lake env lean -j1 Checks.lean`. The
client audit covered 16 declarations and six proof dependency checks.
The independent strict regression in `../TinyInterval` also passed
`lake env lean -j1 DiamondPilot.lean` and `lake env lean -j1 Checks.lean`.
