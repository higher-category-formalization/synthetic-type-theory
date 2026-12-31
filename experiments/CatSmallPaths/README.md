# Small path codes for the category universe

The two pilots are integrated as
[CatSmallRelation](../../formalization/FlatParameters/FlatParameters/CatSmallRelation.lean)
and [CatSmallPaths](../../formalization/FlatParameters/FlatParameters/CatSmallPaths.lean).
The client imports only the second module and checks the expanded type of
the retraction, the axioms and the transitive dependencies.

For fixed x : T in U₁ take D : T → U₀, e : D x and
r : Π y, D y → (x = y). Encode a path by transporting e. Decode z : D y
by (r x e)⁻¹ · r y z. Cancellation at e followed by path induction proves
decode (encode p) = p. The diagonal correction is needed because r need
not reduce to reflexivity there.

For f : T → U₀ an embedding, take D y = (f x ≃ f y). The seed is the
image of reflexivity under idtoequiv. Given z : D y, ordinary
univalence gives p : f x = f y. In the fiber of f over f y, compare
(x,p) and (y,refl), then project the comparison to T. This uses only
the proposition structure of the fibers. Instantiating f with TT.objects
uses FamilyPaths.objectEmbedding. The resulting term supplies all
Grid.smallPaths codes in one context. Neither a resizing rule nor a
Segal witness for Cat is needed for this step.

Run from formalization/FlatParameters

    lake build FlatParameters.CatSmallPaths
    lake env lean ../../experiments/CatSmallPaths/Examples.lean
