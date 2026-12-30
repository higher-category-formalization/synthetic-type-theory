# Local lifts

## Review 1. What a simplex of witnesses remembers

The initial experiment used the full simplicial subset of the arrow
object on locally Cartesian edges (Cartesian orientation, as in
[Cocartesian](../../formalization/Cocartesian/)). This avoids a choice
of fibrant replacement and works before imposing a fibration hypothesis.
The request map records both the base cylinder and the target. A first
test was to transpose its simplices back to ordinary cylinders. The
two strict equations survive, and each restriction to a vertex satisfies
the original HTT local predicate. Conversely, each such cylinder lands
in the subcomplex. These are inverse operations for every parameter
and restriction commutes with transposition. Evaluating at the universal
request identifies existence of a section with the previous selection
test. Checked in Lean. This comparison alone says nothing about paths
between different lifts.

## Review 2. Do choices extend, and what is held fixed?

The Cartesian hypothesis supplies right lifting against marked anodyne
maps. The marked prism used here glues the given lift on a simplicial
subset to the requested endpoint everywhere. The map below this square
is the specified cylinder in the base. It need not be constant in time.
The minimal parameter marking ensures exactly the vertex tests needed
by the comparison. This proves the request projection is a trivial Kan
fibration. Conversely, for an inner fibration, the resulting section
forces closure under composition by the square argument of Cocartesian.

For a single request only its restricted display has to be trivial.
This holds when the base cylinder factors through a map along which
the original fibration becomes Cartesian. The proof transports the
partial cylinder itself to that pullback. In the section space, a new
parameter varies the lifts while retaining *both* components of the
request. Its terminal map lifts against all monomorphisms, so the
space is Kan and simplicially homotopy equivalent to a point. Checked
in Lean. This does not make the collection of choices a subsingleton.

## Review 3. How much local existence is really used?

For a fixed edge the first proof still asked for Cartesian lifting at
*all* targets above that edge. The stronger test starts with only an
inner fibration. In positive dimension the boundary already contains
every prescribed vertex. In the terminal prism filtration all steps
except the last use inner horns. The base simplex of the last horn
factors through the image of the last vertical edge, and the local
Cartesian test for this very edge supplies the final filler. This
gives the result over varying targets of one fixed edge by assuming
only existence of lifts at the requested vertices. For a single input
any one vertex therefore contracts the whole space.

The other application is to the universal request. Its space of
choices has exactly the strictly natural cleavages as vertices. Here
the first choice supplies the coherent selection needed to deduce
Cartesianness. Thus all further choices extend over arbitrary boundaries.
Checked these results in the experiment before moving the library to
[LocalLifts](../../formalization/LocalLifts/). This distinction matters
for a varying base cylinder. Local lifting for individual edges alone
does not give the triangle argument of Cocartesian.
