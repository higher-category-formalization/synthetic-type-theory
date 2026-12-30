# Coherent local lifts and the Grothendieck construction

Run `lake build` and `lake env lean -j1 Checks.lean` here. The
[experiments](../../experiments/Cocartesian/) record the three stages
and the square argument. The package uses HCFP at 93779082.

```lean
import Cocartesian
open CategoryTheory SSet HigherToposTheory RSTT.Grothendieck
open scoped Simplicial

universe u

example {X S : SSet.{u}} (p : X ⟶ S) :
    IsCocartesianFibration p ↔ InnerFibration p ∧ Coherent p :=
  criterion
```

## The geometric criterion

[Local](Cocartesian/Local.lean) distinguishes three conditions on
`p : X ⟶ S`. Local cocartesian edges are tested after restricting to
the edge of the base. The Lean definitions use the opposite Cartesian
orientation throughout.

* `Pointwise p` includes the inner fibration condition and asks for
  individual local lifts. By `Pointwise.iff_closed` these suffice if
  the two local short edges of every triangle imply a local long edge.
* `Closed p` is precisely that last triangle condition.
* `Coherent p` asks for lifts of families of arrows with their specified
  initial objects. All simplicial parameter objects T are allowed.
  Locality is required at each vertex of T. The quantifiers ask for
  existence of a lift for every input family. They do not supply a
  particular choice of fillers as structure.

[Transfer](Cocartesian/Transfer.lean) proves the quasicategorical
counterpart of [Gratzer, Weinberger and Buchholtz, LICS 2026,
Theorem 26](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/LIPIcs.LICS.2026.52/LIPIcs.LICS.2026.52.pdf#page=13).
For an inner fibration, `Coherent.closed` derives the triangle condition
by evaluating a square of lifts over the 2-simplex. `Coherent.global`
promotes **every** local edge, and `Coherent.cocartesian` gives the
fibration. [Cocartesian](Cocartesian.lean) supplies the converse
`Dual.choose` using exponentials of Cartesian fibrations. No assumption
on the base being a quasicategory is needed.

The model here is simplicial sets with HTT's lifting predicates.
The strict fibers of an inner fibration are quasicategories. To interpret
the source theorem internally one still needs to compare iso-innerness,
the dependent horn type with a path in its boundary, and coherent local
choice with these predicates in the chosen model. The theorem does
not check modal type theory or give a universe closed under all type
formers.

## Diagrams of categories

Open `RSTT.Grothendieck.Construction`. For any simplicial set B at
level u+1, the input `Code B` is a map from Bᵒᵖ to the opposite of
the category of small quasicategories in HCFP. At x it encodes the
**opposite of the desired fiber**. Thus a functor F between desired
fibers is encoded by Fᵒᵖ in the Cartesian base. Reversing the base
and total space also reverses each fiber. Keeping this convention
explicit matters for noninvertible arrows.

* `total b` and `projection b` are the actual simplicial set and map
  over B. The opposite projection is a pullback of HCFP's ambient
  universal Cartesian fibration. `cocartesian` and `coherent` apply to
  the projection. `local_iff` detects the local edges in that universal
  family.
* `restrict` compares restriction along any parameter map into Bᵒᵖ
  with restriction of the classifier along the composite. Its two
  projection equations hold strictly. `value_equivalence` exhibits a
  categorical equivalence from the lifted small category to the strict
  fiber in the Cartesian presentation.
* `exists_action` gives a transition functor over any edge in Bᵒᵖ.
  `action` compares every such functor witnessed by a Cartesian
  cylinder with the action in the input diagram, up to homotopy
  across equivalences on both ends. The proof uses the actual cylinder
  via `BaseChange.transport`. The comparison equivalences can depend
  on the edge and the chosen transition functor. A single coherent
  natural comparison using `value` at all vertices remains to be proved.
* `markedIso` and `classified` give the marked-slice comparison and
  HCFP's `IsCartesianClassifiedBy` predicate. For any other projection
  p, `classified_iff` characterizes being classified by b in terms of
  a Cartesian equivalence to this construction in the marked slice.
  It does not produce a classifying map for every external fibration.
* For an ordinary small C and a strict F from C to small simplicial
  sets with quasicategory values, `fromRelative` gives the comparison
  from the lifted opposite relative nerve. `fromRelative_equivalence`
  proves it is a Cartesian equivalence. The code here uses HCFP's
  `strictQuasicategoryDiagramOppositeNerve` and its correction to the
  variance of HTT Definition 3.3.2.2.

The input for an arbitrary base is already in the dual convention.
For bare covariant diagrams, [OppositeCode](../OppositeCode/README.md)
uses a newer HCFP pin to take objectwise opposites coherently.

## Strict naturality in parameters

Import `Cocartesian.Uniform` for the
[strict selection test](Cocartesian/Uniform.lean). In the Cartesian
orientation consider the simplicial set of requests

\[
 R = S^{\Delta^1} \times_{S} X ,
\]

using evaluation at 1 and the projection p. A map T → R specifies an
arrow of S varying over T and a chosen target in X. Evaluate the
existence statement once at the universal request in R. Pulling the
answer back along the map for each request gives a single choice in
all contexts. The result is strictly natural in T, by equality of
simplicial maps. The structure retains all the local edge tests.

Thus for an inner fibration p, `uniform_iff` characterizes the
cocartesian fibration condition by existence of such a cleavage on
the opposite. Strictness here concerns substitution of parameters.
The construction imposes no split identity or composition equations
on transports. It does not assert uniqueness of a selected cleavage.
