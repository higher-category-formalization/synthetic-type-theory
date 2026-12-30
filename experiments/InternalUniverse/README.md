# An internal family of codes for bisimplicial sets

[Research goals](../../research-goals.md) · [Split displays](../SimplicialModels/README.md) · [Earlier set model](../Semantics/Semantics/Universes.lean)

The universe and its generic family are objects of the same presheaf
category as the shapes and parameters. Codes vary in **both** simplicial
directions. This experiment proves two classification theorems and closure
under fixed shape extensions. It uses Lean 4.36 and existing local
packages. Run `lake build` and `lake env lean Checks.lean`. The latter
checks an actual Foundation horn and audits the experiment namespace,
including private declarations, allowing only `propext` and `Quot.sound`.

## The unrestricted classifier

[Universe](../../formalization/SpaceClassifier/InternalUniverse/Universe.lean) fixes a Lean level u.
A code in bidegree (m,n) assigns a type in level u to each simplex of
the representable rectangle R(m,n), together with restriction maps and
their functoriality laws. Precomposition defines the restriction of codes.
An element of the generic family consists of such a code and an element
in its slot over the top simplex. Thus U and Total live at level u+1.

A `Presentation` of p from E to P chooses a type in level u and a
two-sided identification with each fiber of p. The choices need no
naturality assumption. [Classification](../../formalization/SpaceClassifier/InternalUniverse/Classification.lean)
transports the restrictions in E through these identifications.
`classified_iff` proves that p admits a presentation exactly when it
admits a pullback square to the generic display. The two sides concern
existence of **data**. The proof constructs the maps in both directions.
It does not choose representatives from pointwise existential hypotheses.

`Classification.comparison` identifies E over P with the chosen
pullback. `encode` and `decode` transport sections over any name into
P in any context. The inverse equations are proved and these operations
commute with precomposition. This permits the use of one classification
over P for all subsequent substitutions.

## Extension closure and its size

[SmallExtension](../../formalization/SpaceClassifier/InternalUniverse/SmallExtension.lean) treats an arbitrary
map i from K to L, with L at level s. If p has a presentation at u, the
Leibniz exponential from [Extension.display](../SimplicialModels/SimplicialModels/Extension.lean)
has one at max(u,s). Its fiber over a given parameter consists of choices
in small slots over every simplex of R(m,n) × L. Naturality and agreement
with the specified section on R(m,n) × K are predicates on those choices.
The level of K, of the parameter object and of the total space of p
therefore drops out. This is a Lean universe calculation. A bound by a
fixed cardinal inside a single Lean level would require a separate proof.

[Closure](../../formalization/SpaceClassifier/InternalUniverse/Closure.lean) applies this result to the generic
display itself. For the small shapes of Foundation the resulting code
lands in the **same** U. The code of a particular extension is the composite
of its parameter name and a fixed classifying map. `code_pull` proves
equality of names under substitution. `pack`, `openTerm` and `eval`
satisfy β, η, boundary computation and reindexing. The decoded and original
displays are compared by isomorphism. Their names need not have any
definitional equality. The arity i stays fixed under context substitution.

## A geometric restriction

[Local](../../formalization/SpaceClassifier/InternalUniverse/Local.lean) takes any small family T of test maps
with representable codomains. Restrict the codes to those admitting lifts
over every restriction of the top simplex. The resulting generic map
`Tests.family T` passes the tests. By `Tests.classified` its pullbacks
are exactly the maps with small presentations passing the same tests.
No choices of fillers or model category axioms enter this proof.
Representability is essential to the argument. Each map from a test
codomain is the chart of its top simplex.

[Geometry](../../formalization/SpaceClassifier/InternalUniverse/Geometry.lean) gives two instances.

* `wall_classifier` uses the existing `Double.RectangleTest` with boundary
  in both directions. This is the test for a trivial Reedy fibration.
* `horn_classifier` uses the union of a horizontal boundary and a vertical
  horn, in all positive vertical dimensions. Relating these explicit maps
  to the generators of a chosen Reedy model requires the comparison
  with the external library.

For any T, `Tests.close` needs only the lifting property of the generic
extension display to supply all the coded term operations. For horns,
`horn_closed` accepts preservation by the Leibniz exponential as a geometric
input. Such an input is expected for the horizontal monomorphisms
interpreting shape inclusions. The premise must be proved for the arity
in question. Its level is 0 while both objects of the generic display
are at u+1, so a single-level library may require changing representatives.

## Realignment and fibrancy of the code object

[Realignment](../../formalization/SpaceClassifier/InternalUniverse/Realignment.lean) starts with an inclusion
i from A to B, a code c over A, and a small display p over B whose
pullback along i is identified with the family decoded from c. The
identification gives no equality between c and the restriction of a
previous name for p.

To realign p, choose its fiber presentation on the image of i using the
slots of c and the given pullback comparison. Keep the original
presentation elsewhere. `Image` supplies a pointwise test for membership
and an inverse on the image. The decisions can differ under restriction.
Functoriality of the newly classified family follows from the
restrictions on the same E as before. `Align.names` proves equality of
codes on A, including their restriction maps. `Align.tags` proves that
the chosen comparison of elements on A is preserved too. This works
constructively for both sets of generators by finite tests on their
faces. Arbitrary monos would need corresponding image data.

[Fibrancy](../../formalization/SpaceClassifier/InternalUniverse/Fibrancy.lean) applies this to extending maps
into the code object. The following three statements are equivalent at u.

1. The map from the object of codes for T to the terminal object passes
   the horizontal boundary and vertical horn tests.
2. Each small display passing T over a generating horn wall extends to
   the entire rectangle, up to a pullback square. The extension must
   remain small and pass T.
3. The object of codes for T, as a type over the terminal object, is
   classified by the horn family at level u+1.

See `code_fibrancy` for the first equivalence and `internal_iff` for
the last. For the direction from 2 to 1, apply the hypothesis to the
decoded family and realign the resulting extension. The reverse
direction first classifies, extends the name and then pulls back.
Statement 2 only needs to quantify over total objects at level u+1
because the decoded family lives there. `Tests.extend_of_lifts` also
supplies the extension for original total objects at arbitrary levels.
The separate result `Tests.raiseFamily` codes the smaller generic
**display** at level u+1 unconditionally.

The unrestricted U admits lifts even against walls. Given a family on
the subobject, put empty fibers off it, then realign. However,
`generic_fails` proves that its generic display fails the horn test at
**every** level. The identity display on a generating horn wall extends
by empty fibers to the wall inclusion. A lift of that inclusion against
itself would hit the top simplex, absent from the wall. This example
rules out using empty fibers as a general extension method for small
Reedy fibrations. It leaves open the existence of other extensions.

## Scope

For the Reedy classifier take T to be `horns`. The geometric display
extension in statement 2 remains open. It asks to extend a fibration
across a generating trivial cofibration. This differs from closure of
the universe under the RSTT extension type operation above. The
unrestricted code object and the restricted generic map each satisfy
their own lifting tests. They cannot be combined into a single
universe without handling this remaining geometric obligation.

Univalence requires comparison with equivalences under a chosen
interpretation of identity types. These codes classify displays with
specified small presentations. The experiment makes no claim of a
directed classifier for spaces or categories, resizing, a cumulative
hierarchy, or judgmental equality between alternative classifications.
Adding syntax and proving soundness for the new rules, including
other type formers and their compatibility, remain separate tasks.

The canonical Lean sources for InternalUniverse now live in [formalization/SpaceClassifier](../../formalization/SpaceClassifier). This experiment builds those same modules and retains its own checks.
