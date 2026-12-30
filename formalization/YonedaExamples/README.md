# Applying covariant Yoneda to a Rezk interpretation

Import `YonedaExamples` and open `RSTT.YonedaBridge.Examples`.
This package joins [CoherentYoneda](../CoherentYoneda/) with
[RezkExamples](../RezkExamples/). The underlying geometric theorem
can be used without the finite pointed sets library.

For a Reedy fibrant bisimplicial set X with fibrancy proof r,
let h witness the inhabitance of the RSTT Rezk predicate at the
free type assigned to X.

* `ofRealization r h` proves full faithfulness of the decoded functor.
* `allParameters r h a` compares the actual representable projection at
  a with the family of the value of this functor. The same map works
  after every base change.
* `action r h a b` gives a unique isomorphism in the Kan homotopy
  category from a parameterized transformation, together with the
  calculation of the induced map using §9. The statement quantifies
  over the comparison isomorphism. It asserts no uniqueness of lifts
  before localization.
* `finiteSkeleton` and `finitePointed` apply the first result to the
  two classifying diagrams for finite pointed sets. The small skeleton
  and the category of all finite pointed sets have different ambient
  levels. `finiteRepresentable` applies the second result at any
  object of the larger diagram.

The hypothesis h belongs to the interpretation of the free type.
`RezkExamples.comparison` supplies the geometric completeness needed
for Yoneda. These instances use the classifying diagrams, including
their vertical isomorphisms.

Run `lake build` then `lake env lean -j1 Checks.lean`. The checks
trace the proofs through the comparison with the internal predicate.
