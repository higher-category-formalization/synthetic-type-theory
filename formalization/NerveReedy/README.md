# Ordinary nerves as Reedy-fibrant diagrams

`NerveReedy` connects the ordinary category and family of sets used in
`FamilyTransfer` to the geometric tests of `Reedy`. The namespace is
`RSTT.Simplicial.Split.NerveReedy`. The category's objects, arrows, and
the sets of the family live in the same arbitrary Lean universe.

* `fibrant C` proves Reedy fibrancy of `obj C.object`.
* For `F : Transfer.NerveYoneda.Family C`, the theorems
  `total_fibrant F`, `reedy F`, and `left F` prove Reedy fibrancy
  of the total nerve, the relative matching condition for `map F.π`,
  and its Reedy left fibration condition.

## The argument

`Constant` calls a diagram vertically discrete if every vertical
operator is an isomorphism. Each vertical simplicial set is then
isomorphic to the constant one on its vertices. The proof uses the
unique map to the terminal ordinal. Vertical operators of any horizontal
weighted limit act by postcomposition with natural isomorphisms. Thus
the matching objects are discrete too.

A map out of a discrete simplicial set is a Kan fibration whenever
simplices of its target are determined by any positive-dimensional
horn. To solve a lifting problem, HCFP's `SSet.horn.hom_to_const_eq`
supplies the extension in the source. Uniqueness in the target gives
the other triangle. This uniqueness passes to pullbacks by checking
both projections, as required for the relative matching object. The
resulting theorem `projection` works for every map of vertically
discrete diagrams.

`Nerves` applies this test to the ordinary nerve and the diagram of
elements. Its last step uses the actual strict lifting witness from
`Families.LiftComparison.Elements.witness` via `Transfer.Reedy.a29_test`.
This step depends on the horizontal behavior of the functor. Vertical
discreteness alone would only give the underlying Reedy fibration.

The construction concerns ordinary nerves. It makes no completeness
claim about a nerve with nonidentity isomorphisms and performs no Rezk
completion.

## Verification

Run `lake build` and `lake env lean -j2 Checks.lean` in this directory.
The audit checks all declarations in this package against the three
standard Lean axioms. It also checks the dependence of `left` on the
matching tests, the (A.29) criterion, and the strict witness.
