# LICS Lemma 36, lifting a section from the initial fiber

Each stage was checked in the experimental directory before promotion to
`FlatParameters.Glue36Choose` and its imports.

1. For an arbitrary marked family, path induction on the inverse of the
   initial height identification gives a preimage of the starting value.
   Choose a marked lift of that preimage. Concatenate its projected source
   path with the preimage path before invoking uniqueness in the target.
   Projecting from the type of marked lifts gives equality of entire
   sections. This argument retains an arbitrary path at the source.
2. Apply the argument over an arbitrary product, with a map from the
   initial fiber to every height. The requirements at this stage include
   preservation of marks and the unit law at the bottom. They are both
   visible in the checked term with abstract interval and marking.
3. Substitute the actual product family. The coherent choices supply the
   lifts, Rezk and innerness supply comparison, and the climb map supplies
   the two laws from the preceding stage. The final result in
   `Transport35.Product.stage` carries no further assumptions.

From `formalization/FlatParameters`, build `FlatParameters.Glue36Choose`
and run `lake env lean -j1 ../../experiments/InitialReplacement/Examples.lean`.
The examples expand the result at each universe level and check the
substitution used for the unit law.
