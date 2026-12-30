# Two binders for contextual J

The pilot compared the actual world `G.based A x` with the ordinary
context `Γ, y : A, p : Id(x,y)`. The proofs are now in
[ModalSTT.TwoBinders](../../formalization/ModalSTT/ModalSTT/TwoBinders.lean).
From the built ModalSTT package, run
`lake env lean ../../experiments/BasedContext/Examples.lean`.

1. The world maps are inverse, commute with change of base, and take the
   substitution at any endpoint and proof to the contextual rule.
   The display name of A equals the projection of x by the section law.
   Using that equality makes the comparison with `Split.Paths.induction`
   possible even for an arbitrary local universe name.
2. In the syntax, use the second variable with `endPath`, then apply
   `shiftPath` once for each projection. This derives the map from
   the ordinary telescope to the based context. The converse map and
   the two equations are explicit local premises. The example checks
   a motive containing the second variable and the derived beta rule.
3. Reserving a new slot for the inverse preserves regularity. Every
   existing interpretation extends and agrees on every old expression
   under renaming. Evaluation of the derived eliminator computes the
   chosen two-binder J. This does not prove syntactic admissibility of
   the inverse or conservativity of the extension.
