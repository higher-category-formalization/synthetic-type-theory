# A simplicial interpretation of a typed diagram fragment

`SimplicialModels.Points` now re-exports [Diagrams.Geometry.Points](../../formalization/Diagrams/Diagrams/Geometry/Points.lean).

[Research goals](../../research-goals.md) · [Simplicial comparison](../Simplicial/README.md) · [Graph interpretation](../OpenModels/README.md)

This experiment connects an actual Foundation term to an external map
of bisimplicial sets. In [RS 5.5](https://arxiv.org/pdf/1705.07442v5#page=25)
the input to `isEquiv` is restriction from the triangle to its inner
horn. For **any** bisimplicial object X we establish the following.

1. The term `Tm.restriction horn₂₁` has a typing certificate in the
   fragment. Reading the very same certificate in Foundation produces
   an ordinary typing derivation when given a formed carrier.
2. Reading it with X as the free carrier produces a natural map of
   powers. `interpreted_eq` identifies it with `Double.rs55 X`.
   `compare` then supplies an invertible comparison with
   [RS (A.22)](https://arxiv.org/pdf/1705.07442v5#page=75).
3. The rectangle lifting test of that map says exactly that a term
   with a fixed horn boundary given over the wall of a parameter
   rectangle extends across the rectangle. The test varies the wall
   in both simplicial directions.
4. [Transfer](SimplicialModels/Transfer.lean) joins this interpretation
   to the [weighted-limit experiment](../Weighted/README.md).
   `interpretedMatching` identifies the matching test of the term's
   denotation with all weighted inner horn tests. `hornWall` equates
   these horn tests with extension on rectangle walls.
5. On the vertically discrete nerve of any ordinary category the
   extensions exist uniquely and commute with every change of
   parameter. Their diagonal computes the categorical composite.

The result is about restriction, dependent extensions and their
computations. Interpreting the full proof of 5.5 would additionally
require the type formers in its proof, including a homotopical
interpretation of identity and equivalence.

## Using the comparison

These examples are [checked](Checks.lean) at independent object, arrow
and parameter levels. The first result is a term of an extension with
a prescribed horn. The second and third concern existence of extensions
compatible with given terms on parameter walls.

```lean
import SimplicialModels

open RSTT RSTT.Ordinary RSTT.Simplicial RSTT.Simplicial.Transfer
open RSTT.Simplicial.Transfer.Double RSTT.Simplicial.Families

universe u v w

noncomputable example (C : Cat.{u,v}) {W : Double.{w}} (d : Horn W C.object) :
    Triangle d :=
  Nerve.fill C d

example (X : Double.{u}) : WallExtension X ↔ RectangleTest (a22 X) := wall_a22 X

example (C : Cat.{u,v}) : WallExtension C.object := Nerve.wall C
```

The following application uses the actual inclusion missing face 2.
For ordinary nerves, `Nerve.wall C` supplies the hypothesis.

```lean
import SimplicialModels
open RSTT RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Families
universe u

example (X : Double.{u}) (h : WallExtension X) :
    Weighted.BoundaryTest (Weighted.restriction (inclusion (hornInSimplex 3 2)) X) :=
  tetrahedron X h
```

## The split family construction

[Display](../../formalization/Diagrams/Diagrams/Display.lean) uses a display p from E to P
and a name a from W to P. A term is a lift of a to E. A change of
context acts by precomposition. The identity and composition laws hold
strictly. The context `Sec.context p a` is a pullback, with a generic
variable over it. `Sec.extend` gives its universal property, including
both projection equations and uniqueness.

[Extension](../../formalization/Diagrams/Diagrams/Extension.lean) takes a fixed map
i from K to L, a name on W × L and a term b on W × K over the
restricted name. Its representing display is the Leibniz exponential

```text
E^L → P^L ×_(P^K) E^K      g ↦ (p ∘ g, g ∘ i).
```

The classifying map at W comes from the two transposes of the name
and of b. This description works for every i in presheaves. In the
shape application i is a mono. The display itself is independent of
W. `name_pull` proves equality of classifying maps after substitution.
`classify`, `abstractBody` and `openBody` identify its terms with
sections on W × L having the specified boundary. The section equations
include β, η, evaluation on the boundary, reindexing and computation
after a change of parameter. Equality of natural maps in Lean suffices
for strict semantic equality.

[Diagrams](SimplicialModels/Diagrams.lean) specializes this construction
to the map from X to a point. For arbitrary boundary b the lifts are
now precisely terms filling b. In the empty-boundary case every natural
map from W to X^L gives a term. These are powers in presheaves. At
degree (m,n), an element is a map of **whole diagrams** from the product
of a representable rectangle with L to X. Taking all functions between
the two sets of simplices in degree (m,n) would lose naturality and
change the horn problem. [Stages](SimplicialModels/Stages.lean)
checks this on the same target, the nerve of the one-object category
of endomorphisms of Bool. At degree (1,0) the two sets of shape points
are the triangle and horn for the three-element chain. Changing an
arbitrary function at the long edge leaves its horn restriction
unchanged. Hence this degreewise map fails injectivity, even though
the map on powers has a two-sided inverse.

[Parameters](SimplicialModels/Parameters.lean) allows the parameter X
and the family p from E to X to vary independently. A section of p
along an arbitrary map on W × K is equivalent to a lift of its
transpose through p^K. `square` proves naturality of the interpreted
restriction in X, including on the total object E. For a triangle in X
and a specified horn of lifts, `criterion` proves that lifting through
the Leibniz display agrees with two simultaneous equations involving
the actual restriction and p. `onHorn` computes its value on the horn.

[Relative](SimplicialModels/Relative.lean) constructs the relative
filler whenever restriction is invertible for both E and X. Uniqueness
of extension in X ensures that the extension in E lies over the prescribed
triangle. The construction is stable under any change of parameter.
This applies in particular to every map between vertically discrete
ordinary nerves.

## Which judgments are interpreted

[Syntax](SimplicialModels/Syntax.lean) indexes `Code` by a raw
`RSTT.Ordinary.Tm`, a point and face base, an ordinary variable
profile and a result kind. Kinds are generated by one open carrier,
ordinary arrows, and diagrams on any Foundation shape. The constructors
are variables, ordinary abstraction and application, shape abstraction
and evaluation, and one use of disjunction elimination for two
evaluations of the same diagram. The latter allows different argument
points and requires equality only on the overlap. Each constructor
has its Foundation typing proof in `Code.typed`. The syntactic
certificate supplies the intermediate types needed by evaluation.
The denotation is defined by recursion on that certificate. No special
restriction or retraction operation is built into the evaluator.

- [Points](SimplicialModels/Points.lean) interprets the actual cube
  assignments satisfying all current faces in the existing chain
  models. It checks a `BaseMap` at every degree, composition, point
  substitution and the product presentation of a context extended by a
  shape. Monicity of shape inclusion identifies the two factorizations
  in `pointOn`. This gives equality after adjoining the ordinary
  parameter and pulling back both a dependent name and a section.
- [Guards](SimplicialModels/Guards.lean) computes the choices in the
  finite chain at each stage. Restriction can cause both guards to
  become true. The proof of naturality uses the equation of the two
  points on the overlap in precisely this case. The tests decide truth
  at a given assignment. They say nothing about decidability of tope
  entailment.
- [Meaning](SimplicialModels/Meaning.lean) maps every certificate to a
  natural transformation and evaluates it at an assignment over W.
  The assignment may use generalized variables varying in both
  simplicial directions.
- [Rebase](SimplicialModels/Rebase.lean), [Rename](SimplicialModels/Rename.lean)
  and [Substitution](SimplicialModels/Substitution.lean) prove that the
  actual point substitution, ordinary renaming and simultaneous ordinary
  substitution each have a certificate whose interpretation is the
  corresponding precomposition. Lifting under shape abstraction uses
  point weakening. Lifting under ordinary abstraction uses ordinary
  weakening. These existence statements select certificates uniformly
  over models and assignments at the stated universe levels.
- [Equations](SimplicialModels/Equations.lean) instantiates these results
  on both β and η rules and the two raw substituted terms of `pointOn`.
  It checks independence of the certificate for the restriction term.
- [Triangle](SimplicialModels/Triangle.lean) tests both maps of
  [RS 3.6](https://arxiv.org/pdf/1705.07442v5#page=17).
  `Rect.retract` proves the retraction equation after evaluating
  the actual lambda terms against any diagram over any W. A term on
  the triangle needs no value outside the triangle.
- [Restriction](SimplicialModels/Restriction.lean) computes restriction
  on every open diagram. `Code.asSection` compares that computation
  with the split interpretation of an empty boundary.
- [Fillers](SimplicialModels/Fillers.lean) gives the lifting tests and
  the nerve example. `Nerve.bool_example` checks the order of
  composition for a fixed horn with noncommuting edges.

## Scope and size

The semantic displays allow genuine dependencies and nonempty fixed
boundaries. The syntax-indexed fragment uses the empty-boundary case
and ordinary arrows. A general interpretation of dependent substitution
in arbitrary Foundation telescopes and coherence for unrestricted
derivation trees remain to be proved. In particular the free carrier is
a parameter of this fragment. Providing a fresh type in Foundation
itself or decoding codes for families inside it would need further rules.

The model parameter X, the family E and the semantic context W admit
independent Lean universes. The shape objects are small. The general
exponentials and context extensions use maxima of the relevant levels.
The substitution proofs use a context level large enough to extend by
any of the ordinary arguments. No resizing, classification or internal
universe is assumed.

No Reedy assumptions are needed for the presheaf equations above.
A model of the full theory would also have to establish fibrancy and
its preservation by the chosen operations, realize J and the required
extensionality instances, and compare the interpretation of `isEquiv`
with an external equivalence criterion. Strict uniqueness of a filler
for a nerve is stronger than the lifting test in this experiment.
The test by itself is a predicate defined by lifting diagrams. Its
identification with a Reedy trivial fibration in a chosen model structure
is a separate step. The equivalence of the explicit A.21 tests is checked.

## Reproduction

Use Lean 4.36.0 and run in this directory.

```sh
lake build
lake env lean Checks.lean
```

[Checks.lean](Checks.lean) exercises the public API, prints selected
axiom dependencies and scans the experiment namespace with only
`propext` and `Quot.sound` permitted. The direct dependencies are the local
[Simplicial](../Simplicial/README.md) and [Weighted](../Weighted/README.md)
packages, which bring in Foundation.
