# Recursion on a disjunction

The Lean 4.36.0 pilots were checked before promotion to
[FlatParameters](../../formalization/FlatParameters/FlatParameters/).
From the built package run
`lake env lean -j1 -DElab.async=false ../../experiments/Disjunction/Examples.lean`.
The [clients](Examples.lean) spell out the result type and apply
the introductions to ordinary open arguments under a lock.

## Construction

For propositions P and Q in Uᵢ form the pushout T of P ← P × Q → Q.
[JoinInduction](../../formalization/FlatParameters/FlatParameters/JoinInduction.lean)
reads the two computation paths from the restriction of a dependent
section, retaining the matching condition over the glue.
[JoinBoundary](../../formalization/FlatParameters/FlatParameters/JoinBoundary.lean)
uses Σ elimination to express this condition with two variables.

For p : P the point in T represented by p contracts T. The path to
an element from Q is the glue. On the P side, concatenate the inverse
of the chosen loop at p with the chosen path to the new point.
Cancellation gives reflexivity at the center. This justifies the
overlap by path induction. The contraction from q : Q uses the inverse
glue and the same normalization on Q. See
[JoinAnchors](../../formalization/FlatParameters/FlatParameters/JoinAnchors.lean)
and [JoinContraction](../../formalization/FlatParameters/FlatParameters/JoinContraction.lean).

[DisjunctionChoice](../../formalization/FlatParameters/FlatParameters/DisjunctionChoice.lean)
first eliminates ∥P+Q∥ into isProp(T), a proposition by function
extensionality. For each truncated input we now have a proof of
isProp(T), which licenses the second elimination into T. Both steps
use the sum and truncation rules. For arbitrary A in Uᵢ, maps
f : P → A and g : Q → A with paths f(p) = g(q) give a map T → A
by ordinary pushout recursion. Each contraction compares the chosen
point of T with the corresponding injection. Its image in A and the
pushout computation path give one of the two output laws.

[DisjunctionRule](../../formalization/FlatParameters/FlatParameters/DisjunctionRule.lean)
assembles an actual object term. The two laws hold at every proof of
∥P+Q∥, hence also at the primitive introductions. No statement identifies
the chosen laws with a separately specified higher coherence.

## The inner horn

[HornSquare](../../formalization/FlatParameters/FlatParameters/HornSquare.lean)
uses the rule on i = 1 and j = 0. The overlap path is the composite
y(j) = y(0) = x(1) = x(i) induced by the two face proofs and the
supplied p : x(1) = y(0). Interval sethood makes both face types
propositions. The result sends each point of TT.horn to the target.

[HornRestriction](../../formalization/FlatParameters/FlatParameters/HornRestriction.lean)
takes the center of the restriction fiber supplied by TT.segal.
The function path in that fiber gives an equality at each horn point
by evaluation. The two injections put any point with a face proof
into TT.horn. The resulting laws give the two edge equations.
[HornDiagonal](../../formalization/FlatParameters/FlatParameters/HornDiagonal.lean)
also uses order uniqueness to compare the proofs in TT.diagonal and
the respective edges at the two outer vertices.

[HornOpen](../../formalization/FlatParameters/FlatParameters/HornOpen.lean)
applies the construction in any context to a target in U₀, its Segal
witness, two paths from the interval, and an equality at the common
vertex. The examples project the diagonal, both restrictions and both
endpoint paths. The type of this first witness omits a
two-dimensional equality comparing the two restrictions at the corner
with the given p, or contractibility of the type of triangle extensions.

## The corner equation

[DisjunctionCone](../../formalization/FlatParameters/FlatParameters/DisjunctionCone.lean)
constructs a stronger rule in U₀. Given propositions P, Q, a witness
of P ∨ Q, maps f and g into A, and h(x,y) from f(x) to g(y), it produces
a point z with paths b(x) from z to f(x) and c(y) from z to g(y).
It also supplies b(x) · h(x,y) = c(y).

The chosen point and contraction of the join give a cone over any
map from that join. Path induction proves that the cone commutes
with the action on the gluing path. The pushout equivalence carries
the property of having such a cone to any triple of boundary data.
This step uses the matching field of the triple. For a constant
family, a second path induction shows that decoding a lifted seam
recovers the specified path h. See
[JoinNatural](../../formalization/FlatParameters/FlatParameters/JoinNatural.lean),
[JoinTuple](../../formalization/FlatParameters/FlatParameters/JoinTuple.lean)
and [JoinRecover](../../formalization/FlatParameters/FlatParameters/JoinRecover.lean).

The Segal equivalence transports the whole family of cones along the
identification of the restricted triangle with the horn map. The
vertex of each cone then depends only on a point of the simplex.
[ConeMerge](../../formalization/FlatParameters/FlatParameters/ConeMerge.lean)
compares the paths obtained at the two injections using the
propositionality of the truncation. At the common vertex, path induction
reverses the direction of the overlap and compares the two order proofs.

For a Segal target in U₀ and p from x(1) to y(0),
[HornCoherentOpen](../../formalization/FlatParameters/FlatParameters/HornCoherentOpen.lean)
gives a triangle F, paths α(i) from F(edge01 i) to x(i), paths β(j)
from F(edge12 j) to y(j), and the equation

    α(1) · p = ap (λ q, F(triangleAt 1 0 q)) (orderUnique 0 1 (botLe 1) (leTop 0)) · β(0).

The open term and its type commute with substitution. The last examples
in [Examples.lean](Examples.lean) check the entire statement and show
how to project the two restrictions and the corner path. These results
do not prove contractibility of coherent fillers or identify the two
independently constructed fillers.
