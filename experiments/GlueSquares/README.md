# Changing and restricting a glued family

Suppose f and g are maps of families on X : U₁. In the square

    A  -- f --> B
    |           |
    h           k
    |           |
    C  -- g --> D

assume that h and k induce equivalences of total types and that
k(f(z)) = g(h(z)) pointwise. The fibers are small.

1. GlueSquarePoint checks the open argument with a variable for
   each of the types, functions and proofs. The two sides of the
   commuting square are compared using function extensionality.
   Ordinary univalence turns it into a path of triples.
2. GlueSquareFamily reflects both equivalences to *all* points.
   GlueSquarePath abstracts the point argument. GlueSquareRebuild
   applies reconstruction to this path and computes both ends.
3. GlueSquareBundle packages the function, preservation and
   invertibility of the total map. GlueSquareTransport transports
   this term when either family changes. The reflexivity checks
   compute back to the same package.
4. GlueSquarePull proves preservation of total invertibility under
   arbitrary base change in U₁ by going to the components and
   applying the contraction transfer at each point of the new
   total space. The underlying map computes to precomposition.
5. GlueSquareRestrict applies these operations to Lemma 36. This
   gives a specific comparison once the geometric square, its
   vertical equivalences, the base map and the path identifying
   the source have been supplied. The triangle case still needs
   these inputs.

The sources were checked here before integration into
[GlueSquareRestrict](../../formalization/FlatParameters/FlatParameters/GlueSquareRestrict.lean)
and its imports. Run `lake build FlatParameters.GlueSquareRestrict`
and `lake env lean ../../experiments/GlueSquares/Examples.lean`
from formalization/FlatParameters. The independent client also
checks that the proof graph contains neither raw classifier code.
