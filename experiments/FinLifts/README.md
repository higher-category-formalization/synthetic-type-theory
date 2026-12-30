# CoCartesian lifts and operation spaces over finite pointed sets

Run `lake build` and `lake env lean -j1 Checks.lean` in this directory.
Import `FinLifts` and open `RSTT.FinLifts`.

This experiment tests the three conditions of
[Higher Algebra, Definition 2.1.1.10](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=174)
on two nerves of small categories. The base is the skeleton
`Pointed.Size` of finite pointed sets, with every pointed function.
The [earlier groupoid example](../FinGeometry/) supplies its active and
inert maps, standard projections, and fiberwise sums.

## Two examples with the same colors

Fix an abelian group A in `Type 0`. A color is an integer. The set of
arrows from a to b is a copy of A if a ≤ b, and is empty if a > b.
Composition adds the labels. In particular, there are noninvertible arrows
and the automorphism group at every color is A.

An object over ⟨n⟩ is a list of n colors. For a pointed function
f from ⟨n⟩ to ⟨m⟩, an operation from x to y over f consists of a label
in A at every output j, subject to

$$
\sum_{i\, :\,f(i)=j} x_i \le y_j.
$$

Only the non-basepoint outputs participate. Empty sums are zero.
For a further arrow over g with labels b, the composite has labels
$g_!a+b$, where $g_!$ sums the labels of the first arrow.
[Basic](FinLifts/Basic.lean) defines the category and the projection.
A proposition q controls which pointed functions are admitted.

| Projection | Admitted base maps | Lifts over inert maps | CoCartesian fibration | Left fibration |
| --- | --- | --- | --- | --- |
| `p True A` | All | Yes | Yes | No |
| `p False A` | Inert | Yes | No | No |

The two projections have identical categories over each object of the
base. Only the first allows the binary fold. `everywhere` and `restricted`
verify the distinction with the HCFP predicate. The vertical arrow
`rise` from 0 to 1 is noninvertible. Its strict color inequality makes
it fail the cocartesian-edge test. This excludes both projections from
the scope of a left fibration classifier, even though every admitted base
map has a cocartesian lift.

## Comparison with the three conditions

1. **Lifts.** [Nerve](FinLifts/Nerve.lean) identifies the opposite of an
   ordinary nerve with the nerve of the opposite category and transports
   HCFP's Cartesian-edge theorem across this isomorphism.
   `cocartesian_iff` says that an edge in a nerve is cocartesian precisely
   when every factorization problem over a subsequent base map has a
   unique solution. [Lifts](FinLifts/Lifts.lean) specializes this to
   `cocart` for the two operator categories. The color inequalities must
   all be equalities. For sufficiency, the labels of the unique
   factorization are given by subtraction. For necessity, compare with
   the lift whose labels are zero. `marked` is a map of HCFP marked
   simplicial sets, with inert edges marked below and their cocartesian
   lifts above. `inert_lift` specifies an arbitrary source vertex.
2. **Operations over a fixed map.** [Operation](FinLifts/Operation.lean)
   allows every choice of cocartesian projection lifts, with arbitrary
   labels. These lifts force the output colors. Projecting an operation
   selects each output label and adds the decoration of that projection.
   Subtracting the decoration reconstructs the original label.
   Admissibility and the color bound are both detected by the standard
   projections. This includes the case of no outputs, as well as maps
   with empty operation spaces.

   [Mapping](FinLifts/Mapping.lean) gives a subcomplex of HCFP's right
   mapping space. `Mapping.over_iff` checks membership using the actual
   map on mapping spaces. These spaces of a nerve are discrete by the
   ordinary nerve comparison in HCFP. `Mapping.determined` explains why
   the ordinary postcomposition formula on vertices fixes its entire
   simplicial representative. [Splitting](FinLifts/Splitting.lean)
   proves an **isomorphism of simplicial sets** for the operation space
   over f and the product of operation spaces over the composites with
   the standard projections. `Projections.decomposition_π` identifies
   its components, and `Projections.project_app` computes their action
   in every simplicial degree.
3. **Arity and colors.** `gather` builds a list from an arbitrary family
   of unary objects, including the empty list. `assemble_projection`
   provides marked edges to the prescribed objects.
   [Colors](FinLifts/Colors.lean) strengthens this to a strict pullback
   computation for the whole fiber. `Palette.fiber` identifies it with
   the nerve of the category of n-tuples of colors with pointwise
   morphisms. `Palette.lifts` is a natural transformation over each
   admitted map. Its components are cocartesian by `Palette.induced`.
   The standard projections select the corresponding coordinates of
   both objects and arrows. In the all-arrows example the fold adds
   both colors and labels.

## Geometric comparisons

[Family](FinLifts/Family.lean) assembles the functors of the all-arrows
case into a strict diagram in Cat. `Palette.compare` sends its Grothendieck
construction to the category of operators. The functor is fully faithful,
surjective on objects and commutes with the projections and chosen
lifts. The old groupoid-valued diagram includes by a natural transformation
that is fully faithful in each fiber. It picks out the tuples of zero
colors. `Palette.moved` checks the action of the transposition on a
nonconstant label for A = ℤ/2.

[Classifying](FinLifts/Classifying.lean) lifts the walking isomorphism
along both projections. On classifying diagrams this gives Reedy
fibrations over the complete Segal space of finite pointed sets.
`Classifying.arity` computes a strict pullback of bisimplicial sets
over the arity n vertex, using preservation of limits by the coherent
nerve. The markings and the cocartesian-edge test are defined on the
ordinary nerves. An independent cocartesian-edge comparison inside
the Reedy model remains open.

## Scope and checks

The proofs specialize the conditions to ordinary nerves. They use the
strict hom sets to model the right mapping spaces and their composition.
A version for arbitrary quasicategories would have to treat non-discrete
operation spaces and coherent choices of composition. The present tests
do not implement the general theory of ∞-operads, symmetric monoidal
∞-categories or algebras. A further geometric test could let the spaces
of labels themselves carry higher homotopy and compare the maps of
operation spaces without reducing them to their vertices.

[Checks.lean](Checks.lean) scans the package for axioms beyond
`propext`, `Classical.choice` and `Quot.sound`. It also follows opaque
proof bodies to check the HCFP dependencies of the nerve criterion and
the comparison of mapping spaces, as well as the use of the lift and
product results in later proofs. The two `requiresModuleSystem`
warnings in [Mapping](FinLifts/Mapping.lean) refer to direct Mathlib
imports in the old Lean module format.
