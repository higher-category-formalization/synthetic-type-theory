# The flat variable rule

A variable is available exactly when its annotation admits a cell to
the composite of the locks to its right. This test retains the identity
and an idempotent flat modality. Each hom of modalities is a proposition.
The small syntax uses de Bruijn indices for all the binders of a dependent
modal elimination, including its motive. Context decorations check access.

The substitution proof survives the two different binder annotations.
The branch takes the composite annotation. The calculation on the motive
in `motive_beta` checks that the reduct and the introduction impose the
same raw substitution. The negative example `inaccessible` rejects use of
an ordinary variable across a flat lock.

This is an access calculus. An access derivation certifies the variable
policy alone. A model of dependent types must separately validate types,
sections and their equations. Keeping this distinction lets the geometric
calculation use a fibrant display for modal formation and a different
display for annotated extension.

The implementation is now in [Multimodal](../../formalization/Multimodal/). [Examples](Examples.lean) checks both positive and negative cases.
