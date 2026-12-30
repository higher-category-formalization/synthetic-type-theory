# Closed Rezk comparisons

The pilot ran under Lean 4.36.0 against the RezkGeometry manifest and
the split model, with one thread. Its five independent examples check
arbitrary closed types, both external powers, and the two underlying
isomorphisms. Run them from `formalization/RezkGeometry` with
`lake env lean -j1 ../../experiments/ClosedGeometry/Examples.lean`.

## Review

1. The name of a closed type can land in a nonterminal display.
   Replacing that display by a constant declaration would change the
   tag used by the interpreter. Instead, pull back the display to the
   terminal object, then identify diagrams with maps to this pullback.
   The comparison commutes with every shape restriction. The two
   directions of the Segal proof are the interpretations of RS 5.5.
2. For the second test read each edge and each inverse triangle as
   a map into the same pullback. The equality at each restriction
   includes the equation with the name. Applying the projection of
   the pullback is injective on maps because its other coordinate
   has terminal target. In particular the two reverse arrows need
   not agree by definition. We checked the whole finite weight over
   the varying source before applying the completeness criterion.
3. The first transfer yielded complete Segal spaces for the two
   interpreted function types. We then identified their actual
   powers, using β, η and stability of abstraction for the ordinary
   function type. The shape comparison changes universes for the
   horizontal weight. Both statements and the five examples passed
   before promotion.

The result about arbitrary closed syntax is in the language with one
free type declaration. The diagram and arrow isomorphisms themselves
apply to all split families over the terminal object.
