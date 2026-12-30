# Pointed vertical triangles

Fix a line A of small types. Write S for its dependent sections,
p for evaluation at zero, T for its dependent triangles and r for
the map to B = Σ(f,g : S). p f = p g. Fix x : A(0), and put
D = Σ(f : S). p f = x. All the equalities here are identity types.

1. Mark a boundary b by a path p(b.1) = x. The resulting type B′
   maps to D × D by transporting the marking along the common path.
   `Vertical.isEquivTyped` proves that **this map** is an equivalence.
   The inverse `label` eliminates the second marking using J and
   applies the resulting function to the first. Both composites retain
   paths in Σ-types. No proposition hypothesis is imposed on A(0).
2. For any r : T → B, d : B → U and marked boundary (b,u), compare
   the fibers of r over b and of Σ(t : T).d(r t) → Σ(b : B).d b over
   (b,u). To transport contractibility forward, reduce a decorated
   point in the latter fiber by J. To reflect it, exhibit the former
   fiber as a retract. This calculation requires the marking u.
3. Set d(b) = (p(b.1) = x). For v : D, let E(v,w) be the fiber of
   the marked restriction over label(v,w). `Vertical.criterionTyped`
   proves an equivalence between the local condition for v.1 and
   Π(w : D). isContr E(v,w). The inverse uses the path comparing
   a reconstructed boundary to the given one. Both predicates are
   propositions by contractibility of contraction data and funext.
4. `LocalSelection.vertTyped` specializes the derivation to the actual
   restriction `TT.toBoundary`. `vertBeta` computes its type to
   `statement iffInitial`. To keep kernel checks small, each component
   of the conversion has its own proof.

This reaches the initiality test needed for Lemma 31. The edges in E
are marked dependent triangles. An identification with arrows of D
has not been assumed. Comparing two initial elements still requires
inverse diagrams and the Rezk argument in D.

Run `lake env lean ../../experiments/VerticalEdges/Examples.lean`
from `formalization/FlatParameters` after building the library.
