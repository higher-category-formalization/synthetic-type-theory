# Restricting the readout to fixed endpoints

Let T : U₁, D : T → U₀, I : U₀ and l,r : I. For a family of maps
m(e) : D(e l) → D(e r), suppose both D and the readout

    R : (I → T) → Σ U,V : U₀, U → V
    R(e) = (D(e l), D(e r), m(e))

are embeddings. Then for each a,b : T there is an embedding

    F : (Σ e : I → T, (e l = a) × (e r = b)) → (D a → D b).

[The map](../../formalization/FlatParameters/FlatParameters/Fiber38Map.lean)
transports m(e) first along the source path and then along the target path.

1. [The criterion](../../formalization/FlatParameters/FlatParameters/Fiber38Cover.lean)
   proves that each fiber of F is a proposition if there is a proposition
   P(f) mapping onto that fiber. It suffices to cover the canonical points
   (h,refl) in the fibers over F(h), by induction on the equality in a fiber.
2. Take P(f) to be the fiber of R at (D a, D b, f). To construct its map
   to the fiber of F, allow an arbitrary record (U,V,g) and names of U,V
   under D. At a record R(e) with its canonical names, use the edge with
   reflexive endpoints. [Extension](../../formalization/FlatParameters/FlatParameters/Fiber38Point.lean)
   to arbitrary names uses propositionality of both decoder fibers.
   Each extension normalizes its chosen paths so the value at the canonical
   pair of names agrees with the original point.
3. [Transport](../../formalization/FlatParameters/FlatParameters/Fiber38Recover.lean)
   the extension along the equality in the fiber of R. Its value on the
   diagonal computes as above. Induction on both endpoint paths and
   dependent pair elimination now give the required coverage of (h,refl).
   This proves propositionality of the actual fibers of F.
4. [The application to Cat](../../formalization/FlatParameters/FlatParameters/Fiber38Actual.lean)
   uses the chosen transport in the decoded family and the embedding of
   the decoder. Given an equality of the two F-images on each line,
   [the final step](../../formalization/FlatParameters/FlatParameters/Fiber38Null.lean)
   reflects it to a path in the fixed-endpoint type. Transport this
   comparison to the joint homotopy fiber and use meet with a varying
   parameter to obtain interval-nullity.

The last step takes an embedding witness for Edge38.read and a proof of
the comparison of images. The independent client checks these premises
and rejects dependencies on the Segal route to hom locality and the
boxed classification of arrows.

Run from formalization/FlatParameters

    lake build FlatParameters.Fiber38Null
    lake env lean ../../experiments/Fiber38/Examples.lean
