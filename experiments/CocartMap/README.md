# The specified map of the square classifier

The [first comparison](../GlobalClassifier/) proves an equivalence
between the two flat types. Here we specify the forward map. Given
a name f : X → Cat, the underlying family of `assign X f` is the
composite of f with `TT.objects`. Its tests are restrictions of the
decoder. For each dimension n the restriction proof compares
acting on a composite with composing the two actions on n-cubes.
It applies in particular to the two point tests, the square test and
the line test. Then upgrade the square test to all triangles and
the local selection to the global one.

In [CocartAssignment](../../formalization/FlatParameters/FlatParameters/CocartAssignment.lean),
`assignBeta` computes the forgetful triangle by object conversion.
`subAssign` checks substitution. In [CocartCanonical](../../formalization/FlatParameters/FlatParameters/CocartCanonical.lean)
the two projections into flat U₀-valued families are embeddings.
For the first one, use uniqueness of labels from Lemmas 31 and 32,
including the comparison of two marked lifts. The second uses
the existing comparison of the fibers. Flat elimination takes the
computed triangle to an internal homotopy on flat elements.
The embedding criterion proves invertibility of ♭assign itself.

The pilot and independent examples passed. The audit uses the
same exclusions as in the first comparison and checks additional
dependencies of the invertibility certificate, including the
commuting triangle and the label argument. It traversed 9190
declarations for the certificate and 9206 for the flat abstraction.
Run `lake env lean -j1 ../../experiments/CocartMap/Examples.lean`
in formalization/FlatParameters. Base and fiber levels and the
interpretation obligations are as in the first comparison.
