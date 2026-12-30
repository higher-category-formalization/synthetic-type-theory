# Category universe experiments

The pilots used the same Lean sources as [ModalUniverses](../../formalization/ModalUniverses/)
compiled in this package against the revisions used in
[Straightening](../../formalization/Straightening/). Lake puts these objects
in the local build directory. This avoids mixing object files for the two
revisions of the HCFP dependency.

## 1. Internal function types

The coherent nerve of a functor quasicategory gives a first comparison.
It leaves a gap at the internal function type. We tested restriction from
the bisimplicial exponential to the exponential of the zeroth rows. For
a Reedy fibrant domain and a complete Segal space as target, the counit
has categorically anodyne columns. Matching maps in the transposed
target are categorical fibrations. Pairing this argument with an
arbitrary monomorphism gives a trivial fibration of the required rows.
The same argument without the parameter gives a lift of a specific
map of rows. This kept the proof independent of the upstream comparison
with coherent realization.

## 2. The type of directed arrows

A comparison ending at a right mapping space left the interpretation of
the synthetic Hom unresolved. We therefore took the actual two-ended
display of horizontal lines and its fiber. We tested its whole zeroth row
by varying the parameter, including both face equations. It is isomorphic
to the cylinder fiber. We checked completeness under that pullback and
Kan fibrancy of the row. The result is a groupoidal complete Segal space.
This allows a prescribed comparison on the row to detect a levelwise
equivalence of the full displays. The final test uses the original flat
resolution raised degree by degree. This avoids a replacement of the
function type by a nerve after taking flat.

## 3. The universal family

We compared the actual split context extension to the Grothendieck
construction by two pullback squares with a common cospan. The underlying
map on horizontal edges is tested by transport on the universal family.
A test of the already universal family alone would not distinguish
passing from failing names. We therefore used the dependent local
selection display on an arbitrary inner fibration. The pullback of its
tiny transpose detects precisely the existence of a classifying name.
The [cubical pilot](../CubicalReflection/CubicalPilot.lean) gives both
outcomes on a single input. A further test transports names and terms
across the unit of a homotopical reflection.

## 4. Category structure and classification

We tested a second presentation using marked families over a point.
Completeness of this presentation is independent of the comparison with
HTT Cat∞. We checked that its names satisfy the tiny criterion by
transport along the equivalence to HTT. Classification retains an actual
diagram of elements and all simplices of the functor category. We also
tested the equivalence of the flattened spaces by comparing the evaluated
counit to the core, then lifting the comparison to the entire display.
The raw signature test consumes only the two formation declarations for
the new Tarski interface. The classification and equivalence results
live in the interpretation.

## 5. Comparison of maps and ordinary universe formation

Full faithfulness initially gave weak equivalences with a common target.
We kept the rectification chosen by the functor and passed from its right
mapping space back to the projective enriched Hom. Postcomposing with
marked unstraightening gives the enriched comparison. Naturality of
the right mapping comparison and one homotopy of its inverse identify
the two paths on every mapping space.

As a last check on type formation we constructed names in the existing
ordinary universe for the codes and the projection. The larger ordinary
universe accommodates both total objects. The previous parameter was a
type declaration. In the second signature both parameters are terms.
The generic application reduces to the name of the pulled back display
and the section comparison has inverse maps under substitution.

## Review before integration

All 21 proof dependency tests and all eleven downstream examples passed.
The declaration audit covered 355 declarations. Only Lean's standard
propositional extensionality, classical choice and quotient soundness
were allowed. The terminal test of the intrinsic category does not
depend on HTT Cat∞. The ordinary decoding derivation does not use the
additional type formation rules. The raw signature test establishes
sound instantiation in the chosen model. It supplies no normalization
theorem for closed universe terms.

Run from [the integrated package](../../formalization/CategoryUniverse).

```sh
lake build
lake env lean -j1 Checks.lean
lake env lean -j1 ../../experiments/CategoryUniverse/Examples.lean
```

## 6. Reindexing and the Reedy total

We tested substitution at a general context map before passing to a
diagram of categories. The split context extension respects identity
and composition definitionally. Two pullbacks with the same cospan
give a strict naturality square for the comparison of total objects.
Uncurrying the internal restriction gives the usual precomposition
on functor categories. The square to the marked target uses a homotopy.

For a base presented by its coherent nerve, the two pullbacks can also
be compared before evaluating on any row. We then used categorical
Brown factorization to send equivalences of quasicategories to levelwise
weak equivalences. Both projections in the factorization induce trivial
Reedy fibrations. This upgrades the comparison with the actual output to
all degrees, and identifies decoding over a point with the lifted small
category by an inhabitant of the interpreted equivalence type.
The integrated audit passed on 406 declarations, 25 proof dependency
tests and 15 client examples.

## 7. Starting with an ordinary name

Testing an already universal family leaves the source of ordinary names
implicit. We first removed the ambient inner fibration hypothesis from
the geometric subcomplex test. On the selected subcomplex the horn
problem over each simplex pulls back along that very simplex. This
proves innerness of the selected universal projection and allows the
passage from local to global. Applying this to the horizontal row of
the ordinary universe gave an actual mono. The reverse size test
recovers a small fiber in each degree directly from the original slot.

In the other direction a section of the universal Grothendieck family
is determined by a map into its pullback. HCFP proves degreewise
smallness of the latter for small parameters. We checked the size of
the groupoid weights as well and obtained ordinary u-small slots for
the entire universal display. Thus categorically classified names
admit a representative among the selected names. Passing to a classified
representative twice is homotopic to doing it once. The criterion for
two such representatives to be homotopic uses a comparison preserving
the dependent sections. This test concerns the horizontal row. It calls
for a separate lifting argument to compare all vertical degrees of
general inputs. The new tests passed on 465 declarations, 30 dependency
checks and 18 clients.

## 8. From the horizontal row to the whole ordinary family

The first extension pilot filled one square over a fixed base. We then
kept an arbitrary parameter and prescribed the extension on a boundary.
The resulting restriction map is a trivial Kan fibration. In particular
the space of extensions of given compatible data is contractible.
For complete Segal total objects, detection on the horizontal row gives
a levelwise weak equivalence. Transferring and reflecting the edge test
turns this into a comparison with the marked family.

We also checked both directions of the comparison with a vertical path
of ordinary names. In one direction ordinary univalence gives a path.
In the other we read its J-induced equivalence and decode the resulting
map. This works for a fixed classified name and an arbitrary parameter.

## 9. Removing the total-space hypothesis

The initial criterion required the ordinary total to be complete Segal.
In the forward implication, the relative inner and Rezk tests imply
this from completeness of the base. For the converse we tested
invariance of both Rezk restrictions under a retract obtained from
Brown factorization. The total is already Reedy fibrant, so this
applies to the weak equivalence read from the path. The final clients
use arbitrary ordinary names over complete Segal bases. They test the
criterion, recognition of a prescribed name and stability under change
of base. The integrated check passed on 566 declarations, 40 dependency
tests and 26 examples.

## 10. Internal witnesses for both maps of space-valued diagrams

The earlier [diagram tests](../ModalSTT/README.md) computed two
levelwise weak equivalences. We tested their actual sources and
targets against the internal equivalence predicate. The general power
comparison from SpaceFamilies transports Reedy fibrancy of a map
through exponentiation. Taking the fiber over a small terminal object
then requires changing the size of the base in the horn test.
Consequently both equivalence witnesses use the original section
objects, with no replacement or fibrancy assumption on C.
The audit passed on 575 declarations, 42 dependency tests and 28 clients.

## 11. Classifying the same ordinary name with the second universe

The first comparison with families over the point used maps on the
horizontal row. We tested the comparison as an inhabitant of the
internal equivalence type, then constructed the reverse map on all
rectangles. Its zeroth row computes the inverse from straightening
over the point. The counit and recognition of a fixed classifier now
give a name for every ordinary family passing the test. The unit
cancels the comparison when checking whether two such names classify
the same family. The two new clients quantify over complete Segal
bases and assume no classifier for the input. All 30 clients and 45
dependency tests passed with 587 declarations audited.
